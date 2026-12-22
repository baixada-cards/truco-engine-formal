import Truco.RustTransitionModel
import Truco.RustEquivalence

namespace Truco.RustTransitionEquivalence

open Engine RustTransitionModel RustEquivalence

private theorem leader_eq (h : Hand) : ordinaryLeader h = h.leader := expected_leader h

private theorem turn_eq (h : Hand) : ordinaryTurn h = h.cardTurn := by
  unfold ordinaryTurn Hand.cardTurn
  cases h.lead <;> simp [leader_eq, other_player]

theorem next_player (h : Hand) : nextPlayer h = h.actor := by
  cases ph : h.phase <;> simp [nextPlayer, Hand.actor, ph, turn_eq, other_player]

private theorem ensure_eq (h : Hand) (p : Seat) : ensureActive h p =
    if h.actor = some p then .ok () else .error (h.turnError) := by
  cases ph : h.phase <;> simp [ensureActive, Hand.actor, Hand.turnError, ph, next_player, other_player]

private theorem stake_decode (k : Stake) : stakeOf k.points = some k := by cases k <;> decide

private theorem next_stake (k : Stake) : nextStake k = k.next := by cases k <;> decide

private theorem stake_below (k : Stake) : (k.points < 12) = k.next.isSome := by
  cases k <;> decide

private theorem live_pending {h : Hand} {o : Offer} (v : Valid h) (ph : h.phase = .pending o) :
    eleven h.score = false ∧ h.last = some o.bySeat := by
  have q := (status_live v.status (p := !o.bySeat) (by simp [Hand.actor,ph])).2.1
  simp only [Hand.liveTerms,ph,Bool.and_eq_true,Bool.not_eq_true,beq_iff_eq] at q
  exact ⟨by simpa using q.1.1.1.1.1,q.1.1.2⟩

private theorem card_list (cards : List Held) (b : Bool) :
    (cards.flatMap (fun c => if b then [.card c.id false,.card c.id true] else [.card c.id false])) =
      (cards.flatMap (cardsFor b)).map Prod.fst := by
  induction cards with
  | nil => rfl
  | cons c cs ih => cases b <;> simp [cardsFor,List.flatMap_cons] at ih ⊢ <;> exact ih

private theorem raise_map (k : Stake) : ((RustExtracted.nextRaise k.points).map Action.raiseTo).toList =
    (k.next.map (fun t => Action.raiseTo t.points)).toList := by cases k <;> decide

private theorem bids_map (h : Hand) (p : Seat) (k : Stake) :
    (bids h p k).map Prod.fst =
      if eleven h.score || h.last == some p then [] else (k.next.map (fun t => Action.raiseTo t.points)).toList := by
  unfold bids
  split
  · rfl
  · split <;> simp_all

private theorem play_raise_menu (h : Hand) (p : Seat) (ph : h.phase = .play) :
    (if raiseAvailable h p then ((RustExtracted.nextRaise h.stake.points).map Action.raiseTo).toList else []) =
      (bids h p h.stake).map Prod.fst := by
  unfold raiseAvailable
  rw [ph,raise_map,bids_map,eleven_trigger]
  cases k : h.stake <;> by_cases e : eleven h.score <;> by_cases l : h.last = some p <;>
    simp [k,e,l,Stake.points,Stake.next,beq_false_of_ne]

private theorem pending_raise_menu {h : Hand} {p : Seat} {o : Offer} (v : Valid h)
    (ph : h.phase = .pending o) (act : h.actor = some p) :
    (if reRaiseAvailable h p then ((RustExtracted.nextRaise o.target.points).map Action.raiseTo).toList else []) =
      (bids h p o.target).map Prod.fst := by
  have ⟨e,l⟩ := live_pending v ph
  have opp : (!o.bySeat) = p := by
    change h.actor = some p at act
    rw [Hand.actor,ph] at act
    exact Option.some.inj act
  subst p
  have diff : o.bySeat ≠ !o.bySeat := by cases o.bySeat <;> decide
  rw [bids_map,raise_map]
  simp [reRaiseAvailable,ph,e,l,diff,next_raise,beq_false_of_ne]
  cases o.target <;> simp [Stake.next]

/-- Rust's legal-action vector and Lean's ordered list are equal for every
valid normalized hand and valid seat, including errors and concession. -/
theorem legal_actions (h : Hand) (p : Seat) (v : Valid h) :
    RustTransitionModel.legal h p = h.query p := by
  unfold RustTransitionModel.legal Hand.query
  rw [ensure_eq]
  by_cases act : h.actor = some p
  · simp only [act, ↓reduceIte]
    unfold Hand.legal Hand.choices
    rw [if_pos act]
    cases ph : h.phase with
    | done w => simp [Hand.actor,ph] at act
    | decision q =>
      have e : q = p := by simpa [Hand.actor,ph] using act
      subst q
      simp [Hand.menu,ph]
    | pending o =>
      simp only [Hand.menu,ph,List.map_append,List.map_cons,List.map_nil]
      have r := pending_raise_menu v ph act
      by_cases b : reRaiseAvailable h p <;> simp_all
    | play =>
      have r := play_raise_menu h p ph
      have cards := card_list (h.hands p) (!h.rounds.isEmpty)
      simp only [Hand.menu,ph,List.map_append,hiddenAllowed,r]
      simpa using cards
  · simp [act]

theorem strategic_actions (h : Hand) (p : Seat) (v : Valid h) :
    RustTransitionModel.strategic h p = h.query p true := by
  unfold RustTransitionModel.strategic
  rw [legal_actions h p v]
  unfold Hand.query Hand.strategic
  split <;> rfl


private theorem end_eq (h : Hand) (w : Seat) (k : Stake) : endHand h w k.points = h.close w k := by
  simp [endHand,Hand.close,score_award]

private theorem resolve_eq (h : Hand) (a b : Play)
    (chain : consistent h.turnup.rank (!h.dealer) h.rounds = true)
    (bound : h.rounds.length < 3) : resolveRound h a b = h.resolve a b := by
  unfold resolveRound Hand.resolve
  simp only [leader_eq,compare_plays,originalLeader,first_leader_consistent h chain]
  rw [hand_winner]
  · simp only [Hand.verdict]
    simp only [List.map_append,List.map_cons,List.map_nil]
    cases outcome (!h.dealer) (h.rounds.map Round.winner ++ [comparePlays h.turnup.rank a b]) <;> simp [end_eq]
  · simp; omega

private theorem removed_spec (cards : List Held) (id : String) (c : Held) (rest : List Held)
    (r : removeById cards id = some (c,rest)) : c.id = id ∧ rest = cards.erase c := by
  induction cards generalizing rest with
  | nil => simp [removeById] at r
  | cons a as ih =>
    by_cases eq : a.id = id
    · simp [removeById,eq] at r
      obtain ⟨rfl,rfl⟩ := r
      exact ⟨eq,by simp⟩
    · cases e : removeById as id with
      | none => simp [removeById,eq,e] at r
      | some v =>
        rcases v with ⟨a',remaining⟩
        simp [removeById,eq,e] at r
        obtain ⟨rfl,rfl⟩ := r
        have ⟨his,hrs⟩ := ih remaining e
        have ne : a ≠ a' := by intro q; subst a; exact eq his
        exact ⟨his,by simp [List.erase_cons,beq_false_of_ne ne,hrs]⟩

private theorem card_lookup (cards : List Held) (id : String) (d b : Bool) :
    (cards.flatMap (cardsFor b)).lookup (.card id d) =
      if d && !b then none else (removeById cards id).map (fun x => .put x.1 d) := by
  induction cards with
  | nil => cases b <;> cases d <;> rfl
  | cons a as ih =>
    by_cases e : a.id = id
    · subst id
      cases b <;> cases d <;>
        simp [List.flatMap_cons,cardsFor,List.lookup_append,List.lookup_cons,removeById,ih,BEq.beq]
    · have ne : id ≠ a.id := Ne.symm e
      cases b <;> cases d <;>
        simp [List.flatMap_cons,cardsFor,List.lookup_append,List.lookup_cons,removeById,e,ne,ih,
          beq_false_of_ne]
      all_goals cases removeById as id <;> rfl

private theorem no_card_bid (h : Hand) (p : Seat) (k : Stake) (id : String) (d : Bool) :
    (bids h p k).lookup (.card id d) = none := by
  unfold bids
  split <;> simp_all [List.lookup_cons]
  split <;> simp [List.lookup_cons]

private theorem no_noncard_lookup (cards : List Held) (b : Bool) (a : Action)
    (notCard : ∀ id d, a ≠ .card id d) : (cards.flatMap (cardsFor b)).lookup a = none := by
  apply List.lookup_eq_none_iff.mpr
  intro x mem
  obtain ⟨c,d,_,_,rfl⟩ := card_spec mem
  simpa using notCard c.id d

private theorem apply_play (h : Hand) (p : Seat) (id : String) (down : Bool)
    (v : Valid h) (act : h.actor = some p) : applyPlay h p id down = h.step p (.card id down) := by
  unfold Hand.step Hand.choices
  rw [if_pos act]
  cases ph : h.phase with
  | done w => simp [Hand.actor,ph] at act
  | decision q => simp [applyPlay,Hand.menu,ph,List.lookup_cons,Hand.reject,act,BEq.beq]
  | pending o =>
    simp [applyPlay,Hand.menu,ph,List.lookup_cons,List.lookup_append,no_card_bid,Hand.reject,act,BEq.beq]
  | play =>
    simp only [applyPlay,ph,Hand.menu,List.lookup_append,no_card_bid,Option.or_none,List.lookup_cons]
    rw [card_lookup]
    by_cases hide : down && !hiddenAllowed h
    · have z : down = true ∧ h.rounds = [] := by simpa [hiddenAllowed] using hide
      rcases z with ⟨rfl,e⟩
      simp [hiddenAllowed,e,Hand.reject,act,ph,List.lookup_cons,BEq.beq]
    · have dh : ¬ (down && !(!h.rounds.isEmpty)) = true := by simpa [hiddenAllowed] using hide
      simp only [if_neg hide,if_neg dh]
      cases e : removeById (h.hands p) id with
      | none =>
        have noHide : ¬ (down = true ∧ h.rounds = []) := by simpa [hiddenAllowed] using hide
        simp [e,Hand.reject,act,ph,List.lookup_cons,BEq.beq,noHide]
      | some v' =>
        rcases v' with ⟨card,rest⟩
        obtain ⟨_,erase⟩ := removed_spec (h.hands p) id card rest e
        simp [e,Hand.run,Hand.put,ph,replace,BEq.beq]
        subst rest
        cases ld : h.lead with
        | none => rfl
        | some a =>
          simp only [ld]
          rw [resolve_eq]
          · rfl
          · exact v.board.chain
          · have bound := no_fourth v act
            exact bound


private theorem no_raise_lookup (h : Hand) (p : Seat) (k : Stake) (a : Action)
    (notRaise : ∀ n, a ≠ .raiseTo n) : (bids h p k).lookup a = none := by
  apply List.lookup_eq_none_iff.mpr
  intro x mem
  obtain ⟨_,_,t,_,rfl⟩ := bid_spec mem
  simpa using notRaise t.points

private theorem raise_lookup (h : Hand) (p : Seat) (k : Stake) (n : Nat) :
    (bids h p k).lookup (.raiseTo n) =
    if eleven h.score || h.last == some p then none else
      k.next.bind (fun t => if n = t.points then some (.bid k t) else none) := by
  unfold bids
  split
  · rfl
  · cases e : k.next with
    | none => rfl
    | some t => by_cases ne : n = t.points <;> simp [List.lookup_cons,ne,beq_false_of_ne]

private theorem apply_raise (h : Hand) (p : Seat) (n : Nat) (v : Valid h)
    (act : h.actor = some p) : applyRaise h p n = h.step p (.raiseTo n) := by
  unfold Hand.step Hand.choices
  rw [if_pos act]
  cases ph : h.phase with
  | done w => simp [Hand.actor,ph] at act
  | decision q => simp [applyRaise,Hand.menu,ph,List.lookup_cons,Hand.reject,act,BEq.beq]
  | play =>
    simp only [applyRaise,ph,Hand.menu,List.lookup_append]
    rw [no_noncard_lookup _ _ _ (by intro; simp),raise_lookup]
    simp only [Option.none_or, List.lookup_cons]
    rw [eleven_trigger]
    by_cases e : eleven h.score <;> by_cases l : h.last = some p <;>
      cases k : h.stake <;>
      simp [ph,k,e,l,raiseAvailable,eleven_trigger,Hand.reject,act,Hand.run,bids,Stake.next,Stake.points,next_stake,beq_false_of_ne] <;> split <;> simp_all
  | pending o =>
    have ⟨elevenFalse,last⟩ := live_pending v ph
    have opp : (!o.bySeat) = p := by rw [Hand.actor,ph] at act; exact Option.some.inj act
    subst p
    have diff : o.bySeat ≠ !o.bySeat := by cases o.bySeat <;> decide
    have l : h.last ≠ some (!o.bySeat) := by simp [last,diff]
    simp only [applyRaise,ph,List.lookup_append,Hand.menu]
    rw [raise_lookup,eleven_trigger]
    have n1 : (Action.raiseTo n == .acceptRaise) = false := rfl
    have n2 : (Action.raiseTo n == .fold) = false := rfl
    have n3 : (Action.raiseTo n == .concede) = false := rfl
    simp only [List.lookup_cons,n1,n2,n3,List.lookup_nil,Option.none_or]
    cases k : o.target <;>
      simp [ph,k,elevenFalse,last,l,diff,reRaiseAvailable,next_raise,Hand.reject,act,Hand.run,bids,
        Stake.next,next_stake,beq_false_of_ne] <;> simp [Stake.points] <;> split <;> simp_all

/-- The entire projected action transition agrees with Lean, including every
card id, every numeric raise target, invalid action kinds, and error ordering. -/
theorem apply_action (h : Hand) (p : Seat) (action : Action) (v : Valid h) :
    RustTransitionModel.apply h p action = h.step p action := by
  unfold RustTransitionModel.apply
  rw [ensure_eq]
  by_cases act : h.actor = some p
  · simp only [act, ↓reduceIte]
    cases action with
    | card id down => exact apply_play h p id down v act
    | raiseTo n => exact apply_raise h p n v act
    | acceptRaise | fold | acceptEleven | foldEleven | concede =>
      unfold Hand.step Hand.choices
      rw [if_pos act]
      cases ph : h.phase with
      | done w => simp [Hand.actor,ph] at act
      | decision q =>
        have eq : q = p := by simpa [Hand.actor,ph] using act
        subst q
        simp [Hand.menu,ph,List.lookup_cons,Hand.reject,act,Hand.run,end_eq,other_player,BEq.beq] <;> try exact end_eq h (!p) .one
      | pending o =>
        have opp : (!o.bySeat) = p := by rw [Hand.actor,ph] at act; exact Option.some.inj act
        subst p
        simp [Hand.menu,ph,List.lookup_cons,List.lookup_append,no_raise_lookup,Hand.reject,act,Hand.run,end_eq,other_player,BEq.beq]
      | play =>
        simp only [ph,Hand.menu,List.lookup_append]
        rw [no_noncard_lookup _ _ _ (by intro; simp),no_raise_lookup _ _ _ _ (by intro; simp)]
        simp [List.lookup_cons,Hand.reject,act,ph,Hand.run,end_eq,other_player,BEq.beq]
  · simp [Hand.step,Hand.choices,act,Hand.reject]


/-- Every previously validated state identifies the redundant Rust fields. -/
theorem cache_fields (h : Hand) (v : Valid h) : cached h =
    ⟨h.actor,h.leader,!h.dealer,h.winner,champion h.score⟩ := by
  simp [cached,next_player,leader_eq,originalLeader,first_leader_consistent h v.board.chain,
    Hand.winner,score_winner]
  cases h.phase <;> rfl

private theorem close_cache (h : Hand) (w : Seat) (k : Stake) (v : Valid h)
    (vg : Valid (h.close w k)) : endCaches (cached h) w (h.close w k).score = cached (h.close w k) := by
  rw [cache_fields h v,cache_fields _ vg]
  simp [endCaches,score_winner,Hand.close,Hand.actor,Hand.winner,Hand.leader]

private theorem move_cache_noncard {h g : Hand} {p : Seat} {a : Action} (v : Valid h)
    (ok : h.step p a = .ok g) (nc : ∀ id d, a ≠ .card id d) :
    updateCaches h (cached h) p a g = cached g := by
  have act := (accepted ok).1
  have vg := valid_step v ok
  cases implements ok with
  | put c d ph t held hide => exact (nc c.id d rfl).elim
  | raise k t base ordinary fresh ladder =>
    rw [cache_fields h v,cache_fields _ vg]
    rcases base with ⟨ph,rfl⟩ | ⟨o,ph,rfl⟩ <;>
      simp [updateCaches,Hand.run,Hand.actor,Hand.winner,ph,other_player,Hand.leader]
  | accept o ph =>
    rw [cache_fields h v,cache_fields _ vg]
    simp [updateCaches,Hand.run,Hand.actor,Hand.winner,ph,other_player,Hand.leader,Hand.cardTurn]
    cases h.lead <;> rfl
  | choose ph =>
    have terms := (status_live v.status act).2.1
    have empty : h.lead = none := by
      simp only [Hand.liveTerms,ph,Bool.and_eq_true,Option.isNone_iff_eq_none] at terms
      exact terms.2
    rw [cache_fields h v,cache_fields _ vg]
    simp [updateCaches,Hand.run,Hand.actor,Hand.winner,ph,other_player,Hand.leader,Hand.cardTurn,empty]
  | stop w k a why =>
    rw [cache_fields h v]
    have ce := close_cache h w k v vg
    rw [cache_fields h v] at ce
    rcases why with ⟨ph,rfl,rfl,rfl⟩ | ⟨ph,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ |
      ⟨o,ph,rfl,rfl,rfl|rfl⟩
    · simpa [updateCaches,ph,other_player] using ce
    · simpa [updateCaches,ph,other_player] using ce
    · simpa [updateCaches,ph,other_player] using ce
    · simpa [updateCaches,ph,other_player] using ce
    · have eq : (!o.bySeat) = p := by rw [Hand.actor,ph] at act; exact Option.some.inj act
      subst p
      simpa [updateCaches,ph,other_player] using ce


private theorem move_cache_card {h g : Hand} {p : Seat} {id : String} {down : Bool}
    (v : Valid h) (ok : h.step p (.card id down) = .ok g) :
    updateCaches h (cached h) p (.card id down) g = cached g := by
  have act := (accepted ok).1
  have vg := valid_step v ok
  have actual := apply_play h p id down v act
  rw [ok] at actual
  have bound := no_fourth v act
  have ph : h.phase = .play := by
    cases q : h.phase <;> simp [applyPlay,q] at actual ⊢
    simp [Hand.actor,q] at act
  unfold applyPlay at actual
  simp only [ph] at actual
  split at actual
  · contradiction
  · cases e : removeById (h.hands p) id with
    | none => simp [e] at actual
    | some value =>
      rcases value with ⟨card,rest⟩
      rw [e] at actual
      cases ld : h.lead with
      | none =>
        simp [ld] at actual
        subst g
        rw [cache_fields h v,cache_fields _ vg]
        simp [updateCaches,ld,Hand.actor,ph,Hand.cardTurn,Hand.leader,Hand.winner,other_player]
      | some first =>
        simp only [ld] at actual
        rw [resolve_eq] at actual
        rotate_left
        · exact v.board.chain
        · exact bound
        simp only [Except.ok.injEq] at actual
        subst g
        rw [cache_fields h v,cache_fields _ vg]
        simp only [updateCaches,ld,e,compare_plays]
        rw [hand_winner]
        rotate_left
        · simp; omega
        unfold Hand.resolve
        simp only [Hand.leader,Hand.verdict,List.map_append,List.map_cons,List.map_nil]
        cases w : outcome (!h.dealer) (h.rounds.map Round.winner ++
            [comparePlays h.turnup.rank first ⟨p,card,down⟩]) with
        | none =>
          simp [w,Hand.actor,Hand.cardTurn,Hand.winner,Hand.leader,ph,List.getLast?_append,Round.next]
        | some winner =>
          simp [w,endCaches,score_winner,Hand.close,Hand.actor,Hand.winner,List.getLast?_append,Round.next]


/-- Successful Rust mutations preserve the relationship between every cached
field and the resulting Lean state. The cache update reads the Rust branch,
not the Lean actor, match winner, or current round leader of the result. -/
theorem cache_update (h g : Hand) (p : Seat) (a : Action) (v : Valid h)
    (ok : h.step p a = .ok g) : updateCaches h (cached h) p a g = cached g := by
  cases a with
  | card id down => exact move_cache_card v ok
  | _ => apply move_cache_noncard v ok; intro id d; simp

/-- Full typed action equivalence, including stored next player, current and
original leader, hand winner and match winner. Invalid actions produce the
same error and no successful partial mutation. -/
theorem apply_cached (h : Hand) (p : Seat) (a : Action) (v : Valid h) :
    applyCached h (cached h) p a = (h.step p a).map (fun g => (g,cached g)) := by
  unfold applyCached
  have win : (cached h).handWinner = h.winner := by rw [cache_fields h v]
  have turn : (cached h).next = h.actor := by rw [cache_fields h v]
  rw [win,turn]
  cases ph : h.phase with
  | done w => simp [Hand.winner,Hand.actor,ph,Hand.step,Hand.choices,Hand.reject,Hand.turnError]
    <;> rfl
  | play | pending | decision =>
    simp only [Hand.winner,ph,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    by_cases act : h.actor = some p
    · simp [act,apply_action h p a v]
      cases ok : h.step p a with
      | error e => rfl
      | ok g => simp [cache_update h g p a v ok]
                <;> rfl
    · have dead : h.actor ≠ none := by simp [Hand.actor,ph]
      simp [act,Hand.step,Hand.choices,Hand.reject,Hand.turnError,dead]
      <;> rfl


/-- Rust's initial state construction produces the same stored and derived
fields for every live score. Validation is a separate import operation. -/
theorem new_hand_fields (d : Seat) (s : Scores) (t : Card) (hands : Hands)
    (live : champion s = none) : newHandFields d s t hands = some (deal d s t hands,cached (deal d s t hands)) := by
  by_cases a : s true = 11 <;> by_cases b : s false = 11 <;>
    simp [newHandFields,starting_value d s t hands,deal,stakeOf,eleven_decision,chooser,a,b,
      Stake.points,cached,ordinaryLeader,originalLeader,nextPlayer,ordinaryTurn,other_player,
      RustExtracted.expectedLeader,RustExtracted.firstLeader,score_winner,live]

/-- Independent Lean replay through its ordinary execution API. -/
def leanReplay (h : Hand) : List (Seat × Action) → Except Error Hand
  | [] => .ok h
  | (p,a) :: rest => match h.step p a with
    | .error e => .error e
    | .ok g => leanReplay g rest

/-- Any finite explicit action trace from a valid hand has equal results,
including the first error and all redundant Rust caches on success. -/
theorem replay_equivalence (h : Hand) (actions : List (Seat × Action)) (v : Valid h) :
    RustTransitionModel.replay h (cached h) actions =
      (leanReplay h actions).map (fun g => (g,cached g)) := by
  induction actions generalizing h with
  | nil => rfl
  | cons command rest ih =>
    rcases command with ⟨p,a⟩
    simp only [RustTransitionModel.replay,leanReplay,apply_cached h p a v]
    cases e : h.step p a with
    | error err => rfl
    | ok g => exact ih g (valid_step v e)

end Truco.RustTransitionEquivalence
