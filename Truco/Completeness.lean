import Truco.Games

namespace Truco.Engine
variable {h g : Hand} {p : Seat} {a : Action}

private theorem cards_unique (b : Bool) (l : List Held) (u : (l.map Held.id).Nodup) :
    ((l.flatMap (cardsFor b)).map Prod.fst).Nodup := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons,List.nodup_cons] at u
    have fresh : ∀ d, Action.card c.id d ∉ (l.flatMap (cardsFor b)).map Prod.fst := by
      rintro d m
      obtain ⟨x,mem,eq⟩ := List.mem_map.mp m
      obtain ⟨z,d',held,_,rfl⟩ := card_spec mem
      exact u.1 (List.mem_map.mpr ⟨z,held,(Action.card.inj eq).1⟩)
    specialize ih u.2
    cases b <;> simp only [List.flatMap_cons,List.map_append,cardsFor,↓reduceIte,
      Bool.false_eq_true,List.append_nil,List.cons_append,List.nil_append,List.map_cons,
      List.map_nil,List.nodup_cons,List.mem_cons] at * <;> simp [fresh,ih]

theorem menu_unique (u : h.distinct) (p : Seat) : ((h.menu p).map Prod.fst).Nodup := by
  have ids : ((h.hands p).map Held.id).Nodup := by
    have q := u.1
    simp only [Hand.inventory,List.map_append,List.Nodup,List.pairwise_append] at q
    cases p
    · exact q.1.2.1
    · exact q.1.1
  cases ph : h.phase with
  | done => simp [Hand.menu,ph]
  | decision => simp [Hand.menu,ph]
  | pending o =>
    simp only [Hand.menu,ph,bids]
    split
    · simp
    · split <;> simp
  | play =>
    let l := (h.hands p).flatMap (cardsFor (!h.rounds.isEmpty))
    have cards : ∀ a ∈ l.map Prod.fst, ∃ i d, a = .card i d := by
      intro a m
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
      obtain ⟨z,d,_,_,rfl⟩ := card_spec mem
      exact ⟨_,_,rfl⟩
    simp only [Hand.menu,ph,List.append_assoc,List.map_append,List.Nodup]
    apply List.pairwise_append.mpr
    refine ⟨cards_unique _ _ ids,?_,?_⟩
    · unfold bids
      split
      · simp
      · split <;> simp
    · intro a mem
      obtain ⟨i,d,rfl⟩ := cards a mem
      unfold bids
      split
      · simp
      · split <;> simp

private theorem lookup_mem {l : List Choice} {e : Effect} (u : (l.map Prod.fst).Nodup)
    (m : (a,e) ∈ l) : l.lookup a = some e := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    rcases x with ⟨b,f⟩
    simp only [List.map_cons,List.nodup_cons] at u
    rcases List.mem_cons.mp m with eq | mem
    · cases eq; simp
    · have ne : b ≠ a := by
        intro eq
        subst b
        exact u.1 (List.mem_map_of_mem mem)
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm ne),ih u.2 mem]

private theorem from_menu (u : h.distinct) (actor : h.actor = some p) (e : Effect)
    (m : (a,e) ∈ h.menu p) : h.step p a = .ok (h.run p e) := by
  simp [Hand.step,Hand.choices,actor,lookup_mem (menu_unique u p) m]

/-- Exact correspondence between the relational rules and execution.
Uniqueness is needed because the external action names only a card id. -/
theorem step_iff (u : h.distinct) : h.step p a = .ok g ↔ h.actor = some p ∧ Move h p a g := by
  constructor
  · exact fun ok => ⟨(accepted ok).1,implements ok⟩
  rintro ⟨act,m⟩
  cases m with
  | put c d ph _ held hide =>
    apply from_menu u act (.put c d)
    simp only [Hand.menu,ph,List.mem_append]
    refine .inl (.inl (List.mem_flatMap.mpr ⟨c,held,?_⟩))
    cases d
    · simp [cardsFor]
    · simp [cardsFor,hide rfl]
  | raise k t base ordinary fresh ladder =>
    apply from_menu u act (.bid k t)
    have bid : (Action.raiseTo t.points,Effect.bid k t) ∈ bids h p k := by
      simp [bids,ordinary,fresh,ladder]
    rcases base with ⟨ph,rfl⟩ | ⟨o,ph,rfl⟩ <;> simp [Hand.menu,ph,bid]
  | accept o ph =>
    apply from_menu u act (.resume o.target)
    simp [Hand.menu,ph]
  | choose ph =>
    apply from_menu u act (.resume .three)
    simp [Hand.menu,ph]
  | stop w k a why =>
    apply from_menu u act (.stop w k)
    rcases why with ⟨ph,rfl,rfl,rfl⟩ | ⟨ph,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ |
      ⟨o,ph,rfl,rfl,rfl|rfl⟩ <;> simp [Hand.menu,ph]
    simp [Hand.actor,ph] at act
    simp [act]

end Truco.Engine
