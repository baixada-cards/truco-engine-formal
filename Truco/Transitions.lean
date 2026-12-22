import Truco.State

namespace Truco.Engine
variable {h g : Hand} {p : Seat} {a : Action}

theorem legal_iff : a ∈ h.legal p ↔ ∃ g, h.step p a = .ok g := by
  unfold Hand.legal Hand.step
  cases e : (h.choices p).lookup a with
  | none =>
    have hn := List.lookup_eq_none_iff.mp e
    simp only [List.mem_map]
    constructor
    · rintro ⟨x,m,rfl⟩
      simpa using hn x m
    · simp
  | some k =>
    obtain ⟨l,r,q,_⟩ := List.lookup_eq_some_iff.mp e
    simp [q]

theorem strategic_iff : a ∈ h.strategic p ↔ a ∈ h.legal p ∧ a ≠ .concede := by
  simp [Hand.strategic]

theorem terminal (w : Seat) (e : h.phase = .done w) :
    h.legal p = [] ∧ h.step p a = .error .handOver := by
  simp [Hand.legal, Hand.step, Hand.choices, Hand.actor, e, Hand.reject, Hand.turnError]

theorem out_of_turn (q : Seat) (e : h.actor = some q) (n : q ≠ p) :
    h.legal p = [] ∧ h.step p a = .error .outOfTurn := by
  simp [Hand.legal, Hand.step, Hand.choices, e, n, Hand.reject, Hand.turnError]

theorem accepted (ok : h.step p a = .ok g) :
    h.actor = some p ∧ ∃ k, (a,k) ∈ h.menu p ∧ g = h.run p k := by
  unfold Hand.step Hand.choices at ok
  by_cases act : h.actor = some p
  · rw [if_pos act] at ok
    refine ⟨act, ?_⟩
    split at ok
    · rename_i k eq
      obtain ⟨l,r,q,_⟩ := List.lookup_eq_some_iff.mp eq
      exact ⟨k, by simp [q], (Except.ok.inj ok).symm⟩
    · contradiction
  · simp [act] at ok

theorem can_concede (e : h.actor = some p) : Action.concede ∈ h.legal p := by
  unfold Hand.legal Hand.choices
  rw [if_pos e]
  cases eq : h.phase <;> simp [Hand.menu, eq] <;> simp [Hand.actor,eq] at e

theorem bid_spec {k : Stake} {x : Choice} (m : x ∈ bids h p k) :
    eleven h.score = false ∧ h.last ≠ some p ∧
    ∃ t, k.next = some t ∧ x = (.raiseTo t.points, .bid k t) := by
  unfold bids at m
  split at m
  · contradiction
  · rename_i n
    simp at n
    split at m
    · contradiction
    · rename_i t eq
      exact ⟨n.1,n.2,t,eq,by simpa using m⟩

theorem card_spec {x : Choice} {b : Bool} {l : List Held}
    (m : x ∈ l.flatMap (cardsFor b)) :
    ∃ c d, c ∈ l ∧ (d = true → b = true) ∧ x = (.card c.id d, .put c d) := by
  obtain ⟨c,mc,q⟩ := List.mem_flatMap.mp m
  cases b <;> simp [cardsFor] at q
  · exact ⟨c,false,mc,by simp,q⟩
  · rcases q with rfl | rfl
    · exact ⟨c,false,mc,by simp,rfl⟩
    · exact ⟨c,true,mc,by simp,rfl⟩

/-- A relational specification independent of menu order and lookup. -/
inductive Move (h : Hand) (p : Seat) : Action → Hand → Prop where
  | put (c : Held) (d : Bool) (play : h.phase = .play) (turn : h.cardTurn = p)
      (held : c ∈ h.hands p) (hide : d = true → h.rounds ≠ []) :
      Move h p (.card c.id d) (h.put p c d)
  | raise (k t : Stake)
      (base : (h.phase = .play ∧ h.stake = k) ∨ ∃ o, h.phase = .pending o ∧ o.target = k)
      (ordinary : eleven h.score = false) (fresh : h.last ≠ some p) (ladder : k.next = some t) :
      Move h p (.raiseTo t.points) (h.run p (.bid k t))
  | accept (o : Offer) (pending : h.phase = .pending o) :
      Move h p .acceptRaise (h.run p (.resume o.target))
  | choose (choice : h.phase = .decision p) :
      Move h p .acceptEleven (h.run p (.resume .three))
  | stop (w : Seat) (k : Stake) (a : Action) (why :
      (h.phase = .play ∧ a = .concede ∧ w = !p ∧ k = h.stake) ∨
      (h.phase = .decision p ∧ w = !p ∧ ((a = .foldEleven ∧ k = .one) ∨
        (a = .concede ∧ k = h.stake))) ∨
      ∃ o, h.phase = .pending o ∧ w = o.bySeat ∧ k = o.previous ∧
        (a = .fold ∨ a = .concede)) : Move h p a (h.close w k)

private theorem raise_move {k : Stake} {e : Effect}
    (base : (h.phase = .play ∧ h.stake = k) ∨ ∃ o, h.phase = .pending o ∧ o.target = k)
    (m : (a,e) ∈ bids h p k) : Move h p a (h.run p e) := by
  obtain ⟨ordinary,fresh,t,eq,r⟩ := bid_spec m
  cases r
  exact .raise k t base ordinary fresh eq

theorem implements (ok : h.step p a = .ok g) : Move h p a g := by
  obtain ⟨act,e,m,rfl⟩ := accepted ok
  cases ph : h.phase with
  | done w => simp [Hand.actor,ph] at act
  | play =>
    simp [Hand.actor,ph] at act
    simp only [Hand.menu,ph,List.mem_append,List.mem_singleton] at m
    rcases m with (q|q)|q
    · obtain ⟨c,d,u,v,r⟩ := card_spec q
      cases r
      exact .put c d ph act u (by simpa using v)
    · exact raise_move (.inl ⟨ph,rfl⟩) q
    · cases q
      exact .stop _ _ _ (.inl ⟨ph,rfl,rfl,rfl⟩)
  | decision q =>
    simp [Hand.actor,ph] at act
    subst q
    simp only [Hand.menu,ph,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with r|r|r <;> cases r
    · exact .choose ph
    · exact .stop _ _ _ (.inr (.inl ⟨ph,rfl,.inl ⟨rfl,rfl⟩⟩))
    · exact .stop _ _ _ (.inr (.inl ⟨ph,rfl,.inr ⟨rfl,rfl⟩⟩))
  | pending o =>
    simp only [Option.some.injEq, Hand.actor,ph] at act
    subst p
    simp only [Hand.menu,ph,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with (r|r|r)|q
    · cases r
      exact .accept o ph
    · cases r
      exact .stop _ _ _ (.inr (.inr ⟨o,ph,rfl,rfl,.inl rfl⟩))
    · cases r
      exact .stop _ _ _ (.inr (.inr ⟨o,ph,by simp,rfl,.inr rfl⟩))
    · exact raise_move (.inr ⟨o,ph,rfl⟩) q

theorem pending_answers (o : Offer) (ph : h.phase = .pending o) :
    h.step (!o.bySeat) .acceptRaise = .ok { h with phase := .play, stake := o.target } ∧
    h.step (!o.bySeat) .fold = .ok (h.close o.bySeat o.previous) ∧
    h.step (!o.bySeat) .concede = .ok (h.close o.bySeat o.previous) := by
  simp [Hand.step,Hand.choices,Hand.actor,ph,Hand.menu,List.lookup_cons,Hand.run]
  <;> exact ⟨rfl,rfl⟩

theorem eleven_answers (ph : h.phase = .decision p) :
    h.step p .acceptEleven = .ok { h with phase := .play, stake := .three } ∧
    h.step p .foldEleven = .ok (h.close (!p) .one) := by
  simp [Hand.step,Hand.choices,Hand.actor,ph,Hand.menu,List.lookup_cons,Hand.run]
  <;> rfl

theorem no_hide_first {id : String} (empty : h.rounds = []) :
    Action.card id true ∉ h.legal p := by
  rw [legal_iff]
  rintro ⟨z,ok⟩
  generalize e : Action.card id true = a at ok
  cases implements ok with
  | put c d _ _ _ hide => cases e; exact hide rfl empty
  | stop w k a why => subst a; simp at why
  | _ => contradiction

theorem raise_rules {n : Nat} (ok : h.step p (.raiseTo n) = .ok g) :
    eleven h.score = false ∧ h.last ≠ some p ∧ g.actor = some (!p) ∧
    g.last = some p ∧ ∃ k t, k.next = some t ∧ t.points = n ∧
      g.phase = .pending ⟨p,k,t⟩ := by
  generalize e : Action.raiseTo n = a at ok
  cases implements ok with
  | raise k t _ x y z => cases e; exact ⟨x,y,rfl,rfl,k,t,z,rfl,rfl⟩
  | stop w k a why => subst a; simp at why
  | _ => contradiction

end Truco.Engine
