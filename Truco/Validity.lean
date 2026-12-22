import Truco.Invariants

namespace Truco.Engine

def firstUp (rs : List Round) (lead : Option Play) :=
  (match rs with | [] => lead.toList | r :: _ => r.plays).all (!·.down)

structure Board (h : Hand) : Prop where
  chain : consistent h.turnup.rank (!h.dealer) h.rounds = true
  turn : h.lead.all (·.player == h.leader) = true
  up : firstUp h.rounds h.lead = true

structure Status (h : Hand) : Prop where
  bound : ∀ p, h.score p ≤ 12
  result : match h.winner with
    | none => champion h.score = none ∧ h.liveTerms = true ∧ h.verdict = none
    | some w => h.finishedTerms w = true

structure Valid (h : Hand) : Prop where
  board : Board h
  status : Status h
  count : ∀ q, h.count q = 3
  unique : h.distinct

variable {h g : Hand} {p : Seat} {a : Action}

theorem shape_iff : h.shape = true ↔ Board h ∧ (∀ p, h.score p ≤ 12) ∧
    (∀ p, h.count p = 3) ∧ h.distinct := by
  change (_ && _ && _ && _ && _ && firstUp h.rounds h.lead && _ && _ && _) = true ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨s,t⟩,_⟩,b⟩,u⟩,v⟩,d⟩,x⟩,y⟩
    exact ⟨⟨b,u,v⟩,by rintro (_|_) <;> assumption,by rintro (_|_) <;> assumption,d⟩
  · rintro ⟨⟨b,u,v⟩,s,c,d⟩
    have le : h.rounds.length ≤ 3 := by
      have := c true
      unfold Hand.count at this
      omega
    exact ⟨⟨⟨⟨⟨⟨⟨⟨s _,s _⟩,le⟩,b⟩,u⟩,v⟩,d⟩,c _⟩,c _⟩

theorem before_last_open (h : Hand) (v : h.verdict = none) :
    outcome (!h.dealer) (h.rounds.dropLast.map Round.winner) = none := by
  unfold Hand.verdict at v
  cases r : h.rounds with
  | nil => simp [r,outcome]
  | cons a rs =>
    cases rs with
    | nil => simp [r,outcome]
    | cons b rs =>
      cases rs with
      | nil => simp [r,outcome]
      | cons c rs => simp [r,outcome] at v

theorem validated {n : Option Seat} :
    h.validate n = .ok () ↔ Valid h ∧ n = h.actor := by
  have splitValid : Valid h ↔ h.shape = true ∧
      (match h.winner with
       | none => champion h.score = none ∧ h.liveTerms = true ∧ h.verdict = none
       | some w => h.finishedTerms w = true) := by
    rw [shape_iff]
    constructor
    · intro v
      exact ⟨⟨v.board,v.status.bound,v.count,v.unique⟩,v.status.result⟩
    · rintro ⟨⟨b,s,c,d⟩,r⟩
      exact ⟨b,⟨s,r⟩,c,d⟩
  rw [splitValid]
  cases ph : h.phase <;>
    simp [Hand.validate,Hand.winner,Hand.actor,ph,Except.bind,Bind.bind,pure,Pure.pure,
      throw,MonadExceptOf.throw,Except.pure,Except.error.injEq] <;>
    split <;> simp_all
  all_goals repeat' split
  all_goals simp_all [throwThe, MonadExceptOf.throw, and_assoc, and_comm, and_left_comm]
  all_goals intros _ eq; have prior := before_last_open h eq; simp_all

theorem status_live (s : Status h) (turn : h.actor = some p) :
    champion h.score = none ∧ h.liveTerms = true ∧ h.verdict = none := by
  have := s.result
  cases ph : h.phase <;> simp [Hand.winner,Hand.actor,ph] at this turn <;> exact this

theorem close_status (h : Hand) (w : Seat) (k : Stake)
    (bd : ∀ q, h.score q ≤ 12) (live : h.score (!w) < 12)
    (award : h.stake.points ≤ k.points) (v : h.verdict.all (· == w) = true)
    (lead : h.verdict.isNone || h.lead.isNone = true)
    (earlier : outcome (!h.dealer) (h.rounds.dropLast.map Round.winner) = none)
    (special : (h.close w k).finishedHistory w = true) :
    Status (h.close w k) := by
  constructor
  · intro q
    simp [Hand.close,replace]
    split
    · exact Nat.min_le_left _ _
    · exact bd _
  · have bound := stake_bound k
    have pts := stake_bound h.stake
    change (h.close w k).finishedTerms w = true
    simp [Hand.finishedTerms,Hand.close,replace,v,Hand.verdict] at *
    repeat' apply And.intro
    all_goals first | assumption | omega

theorem pendingSeat_next (actor : Seat) (base prev target : Stake)
    (le : base.points ≤ prev.points) (ladder : prev.next = some target) :
    pendingSeat actor base target = !pendingSeat actor base prev := by
  cases base <;> cases prev <;> cases target <;> cases actor <;> simp_all [Stake.points,Stake.next,pendingSeat,stakeIndex]

theorem opening_bid_from_play (h : Hand) (ph : h.phase = .play)
    (terms : h.liveTerms = true) (ordinary : eleven h.score = false)
    (fresh : h.last ≠ some h.cardTurn) : h.openingBidAllowed = true := by
  simp [Hand.liveTerms,ph,ordinary] at terms
  unfold Hand.openingBidAllowed
  cases u : h.unplayed
  · simp
  · cases k : h.stake <;> simp [k,stakeIndex,Hand.openingAccepted,u,openingLast] at terms ⊢ <;> simp_all

theorem bid_terms {k t : Stake}
    (base : (h.phase = .play ∧ h.stake = k) ∨ ∃ o, h.phase = .pending o ∧ o.target = k)
    (ordinary : eleven h.score = false) (ladder : k.next = some t) (terms : h.liveTerms = true)
    (act : h.actor = some p) (fresh : h.last ≠ some p) :
    (h.run p (.bid k t)).liveTerms = true := by
  simp [Hand.run,Hand.liveTerms,ordinary,ladder]
  rcases base with ⟨ph,rfl⟩ | ⟨o,ph,rfl⟩
  · have turn : h.cardTurn = p := by simpa [Hand.actor,ph] using act
    exact ⟨⟨Nat.le_refl _,by simpa [pendingSeat,Hand.cardTurn,Hand.leader] using turn.symm⟩,
      opening_bid_from_play h ph terms ordinary (by simpa [turn] using fresh)⟩
  · simp [Hand.liveTerms,ph] at terms
    rcases terms with ⟨⟨⟨⟨⟨_,le⟩,lad⟩,_⟩,seat⟩,allowed⟩
    have up := raises_increase _ _ lad
    have parity := pendingSeat_next h.cardTurn h.stake o.previous o.target le lad
    have player : p = !o.bySeat := by simpa [Hand.actor,ph] using act.symm
    exact ⟨⟨Nat.le_trans le (Nat.le_of_lt up),by simpa [player,seat,Hand.cardTurn,Hand.leader] using parity.symm⟩,allowed⟩

theorem opening_accept_parity (actor : Seat) (base prev target : Stake)
    (le : base.points ≤ prev.points) (ladder : prev.next = some target)
    (even : stakeIndex base % 2 = 0) :
    some (pendingSeat actor base prev) = openingLast actor target := by
  cases base <;> cases prev <;> cases target <;> cases actor <;>
    simp_all [Stake.points,Stake.next,pendingSeat,stakeIndex,openingLast]

theorem accept_terms {o : Offer} (ph : h.phase = .pending o) (terms : h.liveTerms = true) :
    (h.run p (.resume o.target)).liveTerms = true := by
  simp [Hand.liveTerms,ph] at terms
  rcases terms with ⟨⟨⟨⟨⟨ordinary,le⟩,lad⟩,last⟩,seat⟩,allowed⟩
  have ne : o.target ≠ .one := by
    have t := raises_increase _ _ lad
    have := stake_bound o.previous
    intro eq
    rw [eq] at t
    exact (Nat.not_lt_of_ge (stake_bound o.previous).1) t
  simp [Hand.run,Hand.liveTerms,ordinary,ne,last,Hand.openingAccepted,Hand.unplayed,Hand.cardTurn,Hand.leader]
  by_cases played : h.unplayed = true
  · have even : stakeIndex h.stake % 2 = 0 := by simpa [Hand.openingBidAllowed,played] using allowed
    have eq := opening_accept_parity h.cardTurn h.stake o.previous o.target le lad even
    simp_all [Hand.unplayed,Hand.cardTurn,Hand.leader]
  · apply Or.inl
    cases r : h.rounds <;> cases l : h.lead <;> simp_all [Hand.unplayed]

theorem choose_terms (ph : h.phase = .decision p) (terms : h.liveTerms = true) :
    (h.run p (.resume .three)).liveTerms = true := by
  have e : eleven h.score = true := by
    by_cases x : h.score true = 11 <;> by_cases y : h.score false = 11 <;>
      simp_all [Hand.liveTerms,ph,chooser,eleven]
  simp [Hand.liveTerms,ph] at terms
  simp [Hand.liveTerms,Hand.run,e,terms.1.1.2]

theorem extend_chain (t : Rank) (l : Seat) (rs : List Round) (a b : Play)
    (chain : consistent t l rs = true)
    (turn : a.player = (rs.getLast?.map Round.next).getD l) (other : b.player = !a.player) :
    consistent t l (rs ++ [⟨a.player, comparePlays t a b, [a,b]⟩]) = true := by
  induction rs generalizing l with
  | nil => simp [consistent,other] at *; exact turn
  | cons r rs ih =>
    simp only [consistent,Bool.and_eq_true,List.cons_append] at chain ⊢
    refine ⟨chain.1,ih _ chain.2 ?_⟩
    cases rs with
    | nil => exact turn
    | cons => simpa [List.getLast?_cons] using turn

private theorem board_copy {z : Hand} (b : Board h) (r : z.rounds = h.rounds)
    (l : z.lead = h.lead) (t : z.turnup = h.turnup) (d : z.dealer = h.dealer) : Board z := by
  rcases b with ⟨c,v,u⟩
  constructor <;> simp_all [Hand.leader]

theorem board_step (ok : h.step p a = .ok g) (b : Board h) : Board g := by
  cases implements ok with
  | put c d _ turn _ hide =>
    rcases b with ⟨ch,v,u⟩
    have face : h.rounds = [] → d = false := by
      intro nil
      cases e : d
      · rfl
      · exact False.elim (hide e nil)
    cases l : h.lead with
    | none =>
      simp only [Hand.cardTurn,l] at turn
      constructor
      · simpa only [Hand.put,l] using ch
      · simp [Hand.put,l,Hand.leader] at *; exact turn.symm
      · cases r : h.rounds with
        | nil => simp [Hand.put,l,r,firstUp,face r]
        | cons => simpa [Hand.put,l,r,firstUp] using (show firstUp h.rounds h.lead = true from u)
    | some x =>
      simp only [Hand.cardTurn,l] at turn
      simp [l] at v
      have ext := extend_chain _ _ _ x ⟨p,c,d⟩ ch v turn.symm
      rw [v] at ext
      have up : firstUp (h.rounds ++ [⟨h.leader,comparePlays h.turnup.rank x ⟨p,c,d⟩,
          [x,⟨p,c,d⟩]⟩]) none = true := by
        cases r : h.rounds with
        | nil => simp [firstUp,r,l,face r] at u ⊢; exact u
        | cons => simp [firstUp,r] at u ⊢; exact u
      unfold Hand.put Hand.resolve
      simp only [l]
      split <;> exact ⟨ext,rfl,up⟩
  | _ => exact board_copy b rfl rfl rfl rfl

private theorem still_playing {z : Hand} (ph : h.phase = .play) (t : h.liveTerms = true)
    (eq : z.phase = .play) (s : z.score = h.score) (k : z.stake = h.stake)
    (last : z.last = h.last) (played : z.unplayed = false) : z.liveTerms = true := by
  simp only [Hand.liveTerms,ph] at t
  simp only [Hand.liveTerms,eq,s,k,last,Hand.openingAccepted,played,Bool.not_false,Bool.true_or,Bool.and_true]
  split <;> simp_all
  split <;> simp_all

theorem ordinary_award (h : Hand) (w : Seat) (k : Stake)
    (live : champion h.score = none) (ordinary : eleven h.score = false) :
    (h.close w k).ordinaryAward w k = true := by
  have low (q : Seat) : h.score q < 11 := by
    unfold champion at live
    simp [eleven] at ordinary
    split at live
    · contradiction
    split at live
    · contradiction
    cases q <;> omega
  have a := low w
  have b := low (!w)
  have bound := stake_bound k
  cases k <;> simp [Hand.ordinaryAward,Hand.close,replace,Stake.points] at * <;>
    all_goals (repeat' apply And.intro) <;> omega

theorem history_direct (h : Hand) (w : Seat) (ph : h.phase = .play)
    (terms : h.liveTerms = true) (live : champion h.score = none)
    (direct : h.terminalDirect w = true) :
    (h.close w h.stake).finishedHistory w = true := by
  unfold Hand.finishedHistory
  cases sp : eleven h.score
  · apply Bool.or_eq_true_iff.mpr
    left
    apply Bool.or_eq_true_iff.mpr
    left
    apply Bool.or_eq_true_iff.mpr
    left
    have aw := ordinary_award h w h.stake live sp
    have acc : h.terminalAccepted = true := by
      simp [Hand.liveTerms,ph,sp] at terms
      unfold Hand.terminalAccepted
      cases k : h.stake <;> simp_all
    simp only [Bool.and_eq_true]
    exact ⟨⟨direct,acc⟩,aw⟩
  · apply Bool.or_eq_true_iff.mpr
    left
    apply Bool.or_eq_true_iff.mpr
    right
    simp [Hand.liveTerms,ph,sp] at terms
    have special : h.score (!w) = 11 ∨ h.score w = 11 := by
      cases w <;> simp_all [eleven,or_comm]
    simp [Hand.close,replace,Hand.terminalDirect,Hand.verdict,Hand.cardTurn,Hand.leader,terms.1,terms.2,Stake.points] at direct ⊢
    rcases special with x|x <;> simp_all <;> omega

theorem history_pending (h : Hand) (o : Offer) (ph : h.phase = .pending o)
    (terms : h.liveTerms = true) (live : champion h.score = none) (v : h.verdict = none) :
    (h.close o.bySeat o.previous).finishedHistory o.bySeat = true := by
  simp [Hand.liveTerms,ph] at terms
  rcases terms with ⟨⟨⟨⟨⟨ordinary,le⟩,lad⟩,last⟩,seat⟩,allowed⟩
  have aw := ordinary_award h o.bySeat o.previous live ordinary
  have fold : (h.close o.bySeat o.previous).terminalFold o.bySeat o.previous = true := by
    simp [Hand.terminalFold,Hand.close,Hand.cardTurn,Hand.leader,le,lad,last,seat,allowed] at aw ⊢
    exact ⟨allowed,aw⟩
  unfold Hand.finishedHistory
  apply Bool.or_eq_true_iff.mpr
  left
  apply Bool.or_eq_true_iff.mpr
  left
  apply Bool.or_eq_true_iff.mpr
  right
  have vclose : (h.close o.bySeat o.previous).verdict = none := v
  simp only [vclose,Option.isNone_none,Bool.true_and,List.any_eq_true]
  refine ⟨o.previous,?_,fold⟩
  cases eq : o.previous <;> simp_all [Stake.next]

theorem history_decision (h : Hand) (p : Seat) (ph : h.phase = .decision p)
    (terms : h.liveTerms = true) (live : champion h.score = none) :
    (h.close (!p) .one).finishedHistory (!p) = true := by
  simp [Hand.liveTerms,ph] at terms
  have chooserScore : h.score p = 11 ∧ h.score (!p) ≠ 11 := by
    cases p <;> simp_all [chooser] <;> split at terms <;> simp_all
  have low : h.score (!p) < 12 := by
    unfold champion at live
    split at live
    · contradiction
    split at live
    · contradiction
    cases p <;> simp_all <;> omega
  unfold Hand.finishedHistory
  apply Bool.or_eq_true_iff.mpr
  right
  simp [Hand.unplayed,Hand.close,replace,terms.1.1.1.2,terms.1.2,terms.2,chooserScore.1,Stake.points]
  omega

theorem status_step (ok : h.step p a = .ok g) (s : Status h) : Status g := by
  have act := (accepted ok).1
  obtain ⟨live,t,v⟩ := status_live s act
  have bd := s.bound
  have lt (q : Seat) : h.score q < 12 := by
    unfold champion at live
    split at live
    · contradiction
    split at live
    · contradiction
    cases q <;> omega
  cases implements ok with
  | stop w k _ why =>
    have award : h.stake.points ≤ k.points := by
      rcases why with ⟨_,_,_,rfl⟩ | ⟨ph,_,(⟨_,rfl⟩ | ⟨_,rfl⟩)⟩ | ⟨o,ph,_,rfl,_⟩
      · exact Nat.le_refl _
      · simp [Hand.liveTerms,ph] at t
        rw [t.1.1.1.2]
        exact Nat.le_refl _
      · exact Nat.le_refl _
      · simp [Hand.liveTerms,ph] at t
        exact t.1.1.1.1.2
    refine close_status h w k bd (lt _) award (by simp [v]) (by simp [v]) (before_last_open h v) ?_
    rcases why with ⟨ph,_,rfl,rfl⟩ | ⟨ph,rfl,kEq⟩ | ⟨o,ph,rfl,rfl,_⟩
    · exact history_direct h _ ph t live (by simp [Hand.terminalDirect]; exact Or.inr (by simpa [Hand.actor,ph] using act.symm))
    · have kOne : k = .one := by
        simp [Hand.liveTerms,ph] at t
        rcases kEq with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [t.1.1.1.2]
      subst k
      exact history_decision h p ph t live
    · exact history_pending h o ph t live v
  | raise k u base ord fresh ladder => exact ⟨bd,live,bid_terms base ord ladder t act fresh,v⟩
  | accept o ph => exact ⟨bd,live,accept_terms ph t,v⟩
  | choose ph => exact ⟨bd,live,choose_terms ph t,v⟩
  | put c d ph _ _ _ =>
    unfold Hand.put
    split
    · refine ⟨bd,?_⟩
      simp only [Hand.winner,ph]
      exact ⟨live,still_playing ph t rfl rfl rfl rfl (by simp [Hand.unplayed]),v⟩
    · unfold Hand.resolve
      dsimp only
      split
      · rename_i w e
        refine close_status _ w _ bd (lt _) (Nat.le_refl _) ?_ (by simp) ?_ ?_
        · rw [e]
          simp
        · simpa [List.dropLast_append] using v
        · apply history_direct _ w
          · exact ph
          · simp [Hand.liveTerms,ph,Hand.openingAccepted,Hand.unplayed] at t ⊢
            split <;> simp_all
          · exact live
          · simp [Hand.terminalDirect,e]
      · rename_i e
        refine ⟨bd,?_⟩
        simp only [Hand.winner,ph]
        exact ⟨live,still_playing ph t rfl rfl rfl rfl (by simp [Hand.unplayed]),e⟩

theorem valid_step (v : Valid h) (ok : h.step p a = .ok g) : Valid g :=
  ⟨board_step ok v.board, status_step ok v.status,
    fun q => (counts_preserved ok q).trans (v.count q), distinct_preserved ok v.unique⟩

theorem valid_trace {n : Nat} (t : Trace h g n) (v : Valid h) : Valid g := by
  induction t with
  | nil => exact v
  | cons ok _ ih => exact ih (valid_step v ok)

end Truco.Engine
