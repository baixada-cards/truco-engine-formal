import Truco.Validity

namespace Truco.Engine
variable {h g : Hand} {p : Seat} {d : Seat} {s : Scores} {t : Card} {cs : Hands}

theorem fresh_iff :
    newHand d s t cs = .ok h ↔ h = deal d s t cs ∧ Valid h := by
  unfold newHand
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure]
  cases e : (deal d s t cs).validate (deal d s t cs).actor with
  | ok u =>
    have v := (validated.mp e).1
    simp [eq_comm]
    exact fun eq => eq ▸ v
  | error err =>
    simp
    intro eq v
    subst h
    have q := validated.mpr (And.intro v (Eq.refl _))
    rw [e] at q
    contradiction

theorem deal_valid (live : ∀ q, s q < 12) (lengths : ∀ q, (cs q).length = 3)
    (unique : (deal d s t cs).distinct) : Valid (deal d s t cs) := by
  refine ⟨⟨rfl,rfl,rfl⟩,⟨fun q => Nat.le_of_lt (live q),?_⟩,?_,unique⟩
  · have win : champion s = none := by simp [champion,Nat.not_le.mpr (live true),Nat.not_le.mpr (live false)]
    by_cases x : s true = 11 <;> by_cases y : s false = 11 <;>
      simp [deal,Hand.winner,Hand.liveTerms,chooser,eleven,x,y,win,Hand.verdict,outcome]
  · intro q
    simp [Hand.count,deal,lengths]

theorem ordinary_open (a : s true ≠ 11) (b : s false ≠ 11) :
    (deal d s t cs).actor = some (!d) ∧ (deal d s t cs).stake = .one ∧
    (deal d s t cs).phase = .play := by
  simp [deal,chooser,a,b,Hand.actor,Hand.cardTurn,Hand.leader]

theorem single_eleven (a : s p = 11) (b : s (!p) ≠ 11) :
    (deal d s t cs).actor = some p ∧ (deal d s t cs).stake = .one ∧
    (deal d s t cs).phase = .decision p := by
  cases p <;> simp [deal,chooser,Hand.actor] at * <;> simp_all

theorem double_eleven (a : s true = 11) (b : s false = 11) :
    (deal d s t cs).actor = some (!d) ∧ (deal d s t cs).stake = .three ∧
    (deal d s t cs).phase = .play := by
  simp [deal,chooser,a,b,Hand.actor,Hand.cardTurn,Hand.leader]

theorem restored {x : Export} :
    restore x = .ok h ↔ h = x.hand.normalize ∧ Valid h ∧ x.leader = h.leader ∧
      x.nextPlayer = h.actor ∧ x.matchWinner = champion h.score ∧ x.hand.leadConsistent = true := by
  have test := @validated x.hand.normalize x.nextPlayer
  simp [restore,Bind.bind,Except.bind,Pure.pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
  by_cases good : x.hand.leadConsistent = true
  · simp [good]
    cases e : x.hand.normalize.validate x.nextPlayer with
    | ok u =>
      obtain ⟨v,n⟩ := validated.mp e
      split
      · dsimp only; split
        · simp only [Except.ok.injEq]
          constructor
          · rintro rfl; exact ⟨rfl,v,by assumption,n,by assumption⟩
          · exact fun q => q.1.symm
        · simp; rintro rfl; simp_all
      · simp; rintro rfl; simp_all
    | error err =>
      rw [e] at test
      split <;> simp_all
      all_goals rintro rfl; simp_all
  · simp [good]

theorem hands_normal (u : h.distinct) : h.normalize.hands = h.hands := by
  cases e : h.lead with
  | none => simp [Hand.normalize,e]
  | some a =>
    have sep := u.1
    simp only [Hand.inventory,Hand.plays,e,List.map_append,List.Nodup,List.pairwise_append] at sep
    have ne : ∀ c ∈ h.hands a.player, ¬(c.id == a.card.id) = true := by
      intro c m
      rw [beq_iff_eq]
      apply sep.2.2
      · cases q : a.player <;> rw [q] at m
        · exact List.mem_append_right _ (List.mem_map_of_mem m)
        · exact List.mem_append_left _ (List.mem_map_of_mem m)
      · simp
    simp only [Hand.normalize,e,List.eraseP_of_forall_not ne]
    funext q
    unfold replace
    split <;> simp_all

theorem consistent_lead (u : h.distinct) : h.leadConsistent = true := by
  cases e : h.lead with
  | none => simp [Hand.leadConsistent,e]
  | some a =>
    have sep := u.1
    simp only [Hand.inventory,Hand.plays,e,List.map_append,List.Nodup,List.pairwise_append] at sep
    simp [Hand.leadConsistent,e,List.all_eq_true]
    intro c m
    apply Or.inl
    intro eq
    exfalso
    apply sep.2.2 c.id ?_ a.card.id ?_ eq
    · cases q : a.player <;> rw [q] at m
      · exact List.mem_append_right _ (List.mem_map_of_mem m)
      · exact List.mem_append_left _ (List.mem_map_of_mem m)
    · simp

theorem normalize_live (v : Valid h) (act : h.actor = some p) : h.normalize = h := by
  have terms := (status_live v.status act).2.1
  have hands := hands_normal v.unique
  suffices h.normalize.last = h.last by
    calc
      h.normalize = { h with hands := h.normalize.hands, last := h.normalize.last } := rfl
      _ = h := by rw [hands,this]
  cases ph : h.phase with
  | done => simp [Hand.actor,ph] at act
  | decision => simp [Hand.liveTerms,ph] at terms; simp [Hand.normalize,ph,terms]
  | pending => simp [Hand.liveTerms,ph] at terms; simp [Hand.normalize,ph,terms]
  | play =>
    by_cases k : h.stake = .one
    · cases z : eleven h.score <;> simp [Hand.liveTerms,ph,k,z] at terms
      simp [Hand.normalize,ph,terms]
    · simp [Hand.normalize,ph,k]

theorem live_roundtrip (v : Valid h) (act : h.actor = some p) : restore h.save = .ok h := by
  exact restored.mpr ⟨(normalize_live v act).symm,v,rfl,rfl,rfl,consistent_lead v.unique⟩

/-- A terminal fold at stake one may clear last raiser during normalization.
It has no effect on either player's observation or future legal actions. -/
theorem roundtrip (v : Valid h) :
    restore h.save = .ok h.normalize ∧ h.normalize.table = h.table ∧
      ∀ q, h.normalize.playerView q = h.playerView q ∧ h.normalize.legal q = h.legal q := by
  cases act : h.actor with
  | some p =>
    rw [normalize_live v act]
    exact ⟨live_roundtrip v act,rfl,fun _ => ⟨rfl,rfl⟩⟩
  | none =>
    obtain ⟨w,ph⟩ : ∃ w, h.phase = .done w := by
      cases e : h.phase <;> simp [Hand.actor,e] at act ⊢
    have eq : h.normalize = { h with last := h.normalize.last } := by
      change { h with hands := h.normalize.hands, last := h.normalize.last } = _
      rw [hands_normal v.unique]
    have vn : Valid h.normalize := by
      rw [eq]
      refine ⟨⟨v.board.chain,v.board.turn,v.board.up⟩,⟨v.status.bound,?_⟩,v.count,v.unique⟩
      have r := v.status.result
      simp only [Hand.winner,ph,Hand.finishedTerms,Hand.verdict] at r ⊢
      -- The normalized last-raiser field is unchanged at stake three.
      by_cases k : h.stake = .one <;> simp [Hand.finishedHistory,Hand.terminalAccepted,Hand.terminalFold,Hand.openingAccepted,Hand.terminalDirect,Hand.ordinaryAward,Hand.normalize,Hand.cardTurn,Hand.leader,Hand.verdict,Hand.openingBidAllowed,Hand.unplayed,ph,k] at r ⊢ <;> exact r
    refine ⟨restored.mpr ⟨rfl,vn,rfl,rfl,rfl,consistent_lead v.unique⟩,?_,?_⟩
    · rw [eq]
      cases k : h.stake <;> simp [Hand.table,Hand.publicView,Hand.publicLast,Hand.normalize,Hand.actor,Hand.leader,Hand.plays,ph,k]
    · intro q
      rw [eq]
      refine ⟨?_,by simp [Hand.legal,Hand.choices,Hand.actor,ph]⟩
      cases k : h.stake <;> simp [Hand.playerView,Hand.publicView,Hand.publicLast,Hand.normalize,Hand.actor,Hand.leader,Hand.plays,ph,k]

theorem normalized_view (v : Valid h) :
    (Game.seated h.normalize).view = (Game.seated h).view := by
  have e := congrArg (fun t => t.2.1) (roundtrip v).2.1
  change h.normalize.publicView = h.publicView at e
  simp only [Game.view,Game.hand,Option.map,e]
  rfl

end Truco.Engine
