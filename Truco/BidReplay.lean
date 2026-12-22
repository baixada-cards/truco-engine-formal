import Truco.Completeness
import Truco.Resolution

namespace Truco.Engine

/-- A finite sequence of accepted engine steps, with its length existentially hidden. -/
def BidReach (h g : Hand) : Prop := ∃ n, Trace h g n

namespace BidReach

theorem refl (h : Hand) : BidReach h h := ⟨0,.nil h⟩

theorem single {h g : Hand} {p : Seat} {a : Action} (ok : h.step p a = .ok g) :
    BidReach h g := ⟨1,.cons ok (.nil g)⟩

theorem trans {h g z : Hand} (a : BidReach h g) (b : BidReach g z) : BidReach h z := by
  obtain ⟨n,a⟩ := a
  obtain ⟨m,b⟩ := b
  induction a with
  | nil => exact ⟨m,b⟩
  | cons step _ ih => obtain ⟨k,seq⟩ := ih b; exact ⟨k+1,.cons step seq⟩

theorem valid {h g : Hand} (a : BidReach h g) (v : Valid h) : Valid g := by
  obtain ⟨_,t⟩ := a
  exact valid_trace t v

end BidReach

/-- Only the phase and raiser fields are changed by an unanswered bid. -/
def Hand.offered (h : Hand) (p : Seat) (prev target : Stake) : Hand :=
  { h with phase := .pending ⟨p,prev,target⟩, last := some p }

private theorem fresh_bid {h : Hand} {target : Stake}
    (ph : h.phase = .play) (ordinary : eleven h.score = false) (unique : h.distinct)
    (fresh : h.last ≠ some h.cardTurn) (ladder : h.stake.next = some target) :
    BidReach h (h.offered h.cardTurn h.stake target) := by
  apply BidReach.single (p := h.cardTurn) (a := .raiseTo target.points)
  exact (step_iff unique).mpr
    ⟨by simp [Hand.actor,ph],.raise _ _ (.inl ⟨ph,rfl⟩) ordinary fresh ladder⟩

private theorem counter_bid (h : Hand) (p : Seat) (prev target next : Stake)
    (ordinary : eleven h.score = false) (unique : h.distinct)
    (ladder : target.next = some next) :
    BidReach (h.offered p prev target) (h.offered (!p) target next) := by
  apply BidReach.single (p := !p) (a := .raiseTo next.points)
  exact (step_iff (show (h.offered p prev target).distinct from unique)).mpr
    ⟨rfl,.raise _ _ (.inr ⟨⟨p,prev,target⟩,rfl,rfl⟩) ordinary
      (by cases p <;> simp [Hand.offered]) ladder⟩

private theorem predecessor (base prev : Stake) (less : base.points < prev.points) :
    ∃ k, k.next = some prev ∧ base.points ≤ k.points ∧ stakeIndex k < stakeIndex prev := by
  cases base <;> cases prev <;> simp_all [Stake.points,Stake.next,stakeIndex] <;>
    first
    | exact ⟨.one,by decide,by decide,by decide⟩
    | exact ⟨.three,by decide,by decide,by decide⟩
    | exact ⟨.six,by decide,by decide,by decide⟩
    | exact ⟨.nine,by decide,by decide,by decide⟩

private theorem chain_pending (h : Hand) (ph : h.phase = .play)
    (ordinary : eleven h.score = false) (unique : h.distinct)
    (fresh : h.last ≠ some h.cardTurn) (n : Nat) :
    ∀ prev target : Stake, stakeIndex prev = n → h.stake.points ≤ prev.points →
    prev.next = some target →
    BidReach h (h.offered (pendingSeat h.cardTurn h.stake prev) prev target) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro prev target eq le next
    by_cases same : h.stake = prev
    · subst prev
      simpa [pendingSeat] using fresh_bid ph ordinary unique fresh next
    · have lt : h.stake.points < prev.points := by
        cases a : h.stake <;> cases prev <;> simp_all [Stake.points] <;> omega
      obtain ⟨k,lad,ge,smaller⟩ := predecessor h.stake prev lt
      have path := ih (stakeIndex k) (by omega) k prev rfl ge lad
      have cor := counter_bid h (pendingSeat h.cardTurn h.stake k) k prev target ordinary unique next
      have parity := pendingSeat_next h.cardTurn h.stake k prev ge lad
      simpa [parity] using path.trans cor

/-- Reconstruct an unanswered alternating raise chain from any eligible
ordinary card turn, keeping the board and accepted stake fixed. -/
theorem replay_pending (h : Hand) (ph : h.phase = .play)
    (ordinary : eleven h.score = false) (unique : h.distinct)
    (fresh : h.last ≠ some h.cardTurn) {prev target : Stake}
    (le : h.stake.points ≤ prev.points) (ladder : prev.next = some target) :
    BidReach h (h.offered (pendingSeat h.cardTurn h.stake prev) prev target) :=
  chain_pending h ph ordinary unique fresh (stakeIndex prev) prev target rfl le ladder

/-- All accepted stakes are reachable by one raise chain from an ordinary
one-point card turn. Its final raiser is fixed by the ladder parity. -/
theorem replay_accepted (h : Hand) (ph : h.phase = .play) (ordinary : eleven h.score = false)
    (unique : h.distinct) (one : h.stake = .one) (last : h.last = none) (k : Stake) :
    BidReach h { h with stake := k, last := openingLast h.cardTurn k } := by
  by_cases isOne : k = .one
  · subst k
    have eq : { h with stake := Stake.one, last := openingLast h.cardTurn Stake.one } = h := by
      cases h <;> simp_all [openingLast]
    rw [eq]
    exact .refl _
  · obtain ⟨prev,next,le,_⟩ := predecessor h.stake k (by cases k <;> simp_all [Stake.points])
    have path := replay_pending h ph ordinary unique (by simp [last]) le next
    have done := (pending_answers ⟨pendingSeat h.cardTurn h.stake prev,prev,k⟩
      (h := h.offered (pendingSeat h.cardTurn h.stake prev) prev k) rfl).1
    have eq := opening_accept_parity h.cardTurn h.stake prev k le next (by simp [one,stakeIndex])
    have final : BidReach (h.offered (pendingSeat h.cardTurn h.stake prev) prev k)
        { h with stake := k, last := openingLast h.cardTurn k } := by
      apply BidReach.single
      simpa [Hand.offered,eq,ph] using done
    exact path.trans final

/-- Every valid pending snapshot has a valid ordinary card-turn predecessor,
with the same accepted stake, cards and scores. The reconstructed bid chain
ends exactly at the snapshot's pending offer. -/
theorem pending_predecessor {h : Hand} {o : Offer} (v : Valid h) (ph : h.phase = .pending o) :
    ∃ g : Hand, Valid g ∧ g.phase = .play ∧ g.rounds = h.rounds ∧ g.lead = h.lead ∧
      g.stake = h.stake ∧ g.score = h.score ∧ g.hands = h.hands ∧
      g.dealer = h.dealer ∧ g.turnup = h.turnup ∧ BidReach g h := by
  have act : h.actor = some (!o.bySeat) := by simp [Hand.actor,ph]
  obtain ⟨live,terms,verdict⟩ := status_live v.status act
  simp [Hand.liveTerms,ph] at terms
  rcases terms with ⟨⟨⟨⟨⟨ordinary,le⟩,lad⟩,last⟩,seat⟩,allowed⟩
  let g : Hand := { h with phase := .play, last := if h.stake = .one then none else some (!h.cardTurn) }
  have unique : g.distinct := v.unique
  have gph : g.phase = .play := rfl
  have fresh : g.last ≠ some g.cardTurn := by
    change (if h.stake = .one then none else some (!h.cardTurn)) ≠ some h.cardTurn
    split
    · simp
    · cases h.cardTurn <;> simp
  have opened : g.openingAccepted = true := by
    unfold Hand.openingAccepted
    change (!h.unplayed || g.last == openingLast h.cardTurn h.stake) = true
    cases u : h.unplayed
    · simp
    · have even : stakeIndex h.stake % 2 = 0 := by simpa [Hand.openingBidAllowed,u] using allowed
      cases k : h.stake <;> simp [k,stakeIndex] at even <;> simp [g,k,openingLast,stakeIndex]
  have gterm : g.liveTerms = true := by
    have ordg : eleven g.score = false := ordinary
    simp [Hand.liveTerms,gph,ordg]
    split
    · rename_i eq
      have e : h.stake = .one := eq
      simp [g,e]
    · rename_i ne
      have e : h.stake ≠ .one := ne
      exact ⟨by simp [g,e],opened⟩
  have good : Valid g :=
    ⟨⟨v.board.chain,v.board.turn,v.board.up⟩,⟨v.status.bound,live,gterm,verdict⟩,v.count,unique⟩
  have path := replay_pending g gph ordinary unique fresh le lad
  have end_eq : g.offered (pendingSeat g.cardTurn g.stake o.previous) o.previous o.target = h := by
    change h.offered (pendingSeat h.cardTurn h.stake o.previous) o.previous o.target = h
    rw [← seat]
    cases h
    cases o
    simp only [Hand.offered] at *
    rw [← ph,← last]
  exact ⟨g,good,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,end_eq ▸ path⟩

private theorem play_card (h : Hand) (c : Held) (ph : h.phase = .play)
    (unique : h.distinct) (mem : c ∈ h.hands h.cardTurn) :
    h.step h.cardTurn (.card c.id false) = .ok (h.put h.cardTurn c false) :=
  (step_iff unique).mpr ⟨by simp [Hand.actor,ph],.put c false ph rfl mem (by simp)⟩

private theorem openingLast_opposite (actor : Seat) (k : Stake) (other : k ≠ .one) :
    openingLast (!actor) k = (openingLast actor k).map (!·) := by
  cases k <;> cases actor <;> simp_all [openingLast,stakeIndex]

/-- Once the opening card has been played, either seat can be the last
accepted raiser at any noninitial stake. Schedule the raising chain on the
first or second card turn, without changing the played card or any score. -/
theorem replay_accepted_two_turns (h : Hand) (ph : h.phase = .play)
    (ordinary : eleven h.score = false) (unique : h.distinct)
    (one : h.stake = .one) (last : h.last = none) (lead : h.lead = none)
    (c : Held) (mem : c ∈ h.hands h.cardTurn) (k : Stake) (nonone : k ≠ .one) (p : Seat) :
    BidReach h { (h.put h.cardTurn c false) with stake := k, last := some p } := by
  let g := h.put h.cardTurn c false
  have step := play_card h c ph unique mem
  have gturn : g.cardTurn = !h.cardTurn := by simp [g,Hand.put,lead,Hand.cardTurn]
  have possible : openingLast h.cardTurn k = some p ∨
      openingLast g.cardTurn k = some p := by
    rw [gturn,openingLast_opposite _ _ nonone]
    cases k <;> cases h.cardTurn <;> cases p <;> simp_all [openingLast,stakeIndex]
  rcases possible with prior|after
  · have path := replay_accepted h ph ordinary unique one last k
    rw [prior] at path
    let b : Hand := { h with stake := k, last := some p }
    have bstep := play_card b c ph unique mem
    have eq : b.put b.cardTurn c false = { g with stake := k, last := some p } := by
      simp [b,g,Hand.put,lead,Hand.cardTurn,Hand.leader]
    exact path.trans (BidReach.single (eq ▸ bstep))
  · have gph : g.phase = .play := by simp [g,Hand.put,lead,ph]
    have ordg : eleven g.score = false := by simpa [g,Hand.put,lead] using ordinary
    have gone : g.stake = .one := by simpa [g,Hand.put,lead] using one
    have glast : g.last = none := by simpa [g,Hand.put,lead] using last
    have path := replay_accepted g gph ordg (distinct_preserved step unique) gone glast k
    rw [after] at path
    exact (BidReach.single step).trans path

private def openingHands (h : Hand) : Hands :=
  match h.lead with
  | none => h.hands
  | some a => replace h.hands a.player (a.card :: h.hands a.player)

private def openingBase (h : Hand) (k : Stake) : Hand :=
  { h with phase := .play, stake := k, last := none, hands := openingHands h, lead := none }

private theorem opening_base_distinct (h : Hand) (r : h.rounds = []) (v : Valid h) (k : Stake) :
    (openingBase h k).distinct := by
  have perm : (openingBase h k).inventory.Perm h.inventory := by
    cases l : h.lead with
    | none => simp [openingBase,openingHands,Hand.inventory,Hand.plays,r,l]
    | some a =>
      cases p : a.player
      · simp [openingBase,openingHands,Hand.inventory,Hand.plays,r,l,p,replace]
        simpa [List.append_assoc] using (List.perm_middle.trans (List.perm_append_singleton a.card (h.hands true ++ h.hands false)).symm)
      · simp [openingBase,openingHands,Hand.inventory,Hand.plays,r,l,p,replace]
        simpa [List.append_assoc] using (List.perm_append_singleton a.card (h.hands true ++ h.hands false)).symm
  exact ⟨(perm.map Held.id).nodup_iff.mpr v.unique.1,
    ((perm.map Held.face).cons _).nodup_iff.mpr v.unique.2⟩

private theorem opening_lengths (h : Hand) (r : h.rounds = []) (v : Valid h) :
    ∀ p, (openingHands h p).length = 3 := by
  intro p
  have c := v.count p
  cases l : h.lead with
  | none => simpa [openingHands,Hand.count,r,l] using c
  | some a =>
    by_cases eq : p = a.player
    · simp [openingHands,Hand.count,r,l,replace,eq] at c ⊢
      omega
    · simpa [openingHands,Hand.count,r,l,replace,eq,Ne.symm eq] using c

private theorem opening_card (h : Hand) (r : h.rounds = []) (v : Valid h)
    (a : Play) (l : h.lead = some a) (k : Stake) :
    let g := openingBase h k
    a.card ∈ g.hands g.cardTurn ∧
      g.put g.cardTurn a.card false = { h with phase := .play, stake := k, last := none } := by
  have actor := v.board.turn
  have up := v.board.up
  simp [r,l,Hand.leader] at actor
  simp [firstUp,r,l] at up
  have turn : (openingBase h k).cardTurn = a.player := by
    simp [openingBase,Hand.cardTurn,Hand.leader,r,actor]
  simp only [turn]
  constructor
  · simp [openingBase,openingHands,l,replace]
  · have cards :
      replace (openingHands h) a.player (((openingHands h) a.player).erase a.card) = h.hands := by
      funext p
      simp [openingHands,l,replace]
      split <;> simp_all
    simp [openingBase,Hand.put,openingHands,l,Hand.cardTurn,Hand.leader,r,actor,up]
    have restored : replace (replace h.hands a.player (a.card :: h.hands a.player)) a.player
        (((replace h.hands a.player (a.card :: h.hands a.player)) a.player).erase a.card) = h.hands := by
      simpa [openingHands,l] using cards
    try rw [restored]
    cases a
    cases h
    simp_all

private theorem opening_base_deal (h : Hand) (r : h.rounds = []) (v : Valid h)
    (live : champion h.score = none) :
    let g := deal h.dealer h.score h.turnup (openingHands h)
    Valid g ∧
      (if eleven h.score then BidReach g (openingBase h .three)
       else BidReach g (openingBase h .one)) := by
  let g := deal h.dealer h.score h.turnup (openingHands h)
  have low (q : Seat) : h.score q < 12 := by
    unfold champion at live
    split at live
    · contradiction
    split at live
    · contradiction
    cases q <;> omega
  have sameInv : g.inventory = (openingBase h .one).inventory := by
    simp [g,deal,openingBase,Hand.inventory,Hand.plays,r]
  have gd : g.distinct := by
    unfold Hand.distinct
    rw [sameInv]
    exact opening_base_distinct h r v _
  have good : Valid g := deal_valid low (opening_lengths h r v) gd
  refine ⟨good,?_⟩
  by_cases sp : eleven h.score = true
  · simp [sp]
    cases c : chooser h.score with
    | none =>
      have both : h.score true = 11 ∧ h.score false = 11 := by
        by_cases x : h.score true = 11 <;> by_cases y : h.score false = 11 <;>
          simp_all [eleven,chooser]
      have eq : g = openingBase h .three := by
        cases h
        simp_all [g,deal,openingBase,openingHands]
      change BidReach g (openingBase h .three)
      rw [eq]
      exact BidReach.refl _
    | some p =>
      have notBoth : ¬(h.score true = 11 ∧ h.score false = 11) := by
        intro both
        simp [chooser,both.1,both.2] at c
      have ph : g.phase = .decision p := by simp [g,deal,c]
      have step := (eleven_answers (h := g) ph).1
      have eq : { g with phase := .play, stake := .three } = openingBase h .three := by
        cases h
        simp_all [g,deal,openingBase,openingHands]
      exact BidReach.single (eq ▸ step)
  · have ord : eleven h.score = false := Bool.eq_false_iff.mpr sp
    have scores : h.score true ≠ 11 ∧ h.score false ≠ 11 := by simpa [eleven] using ord
    have eq : g = openingBase h .one := by
      cases h
      simp_all [g,deal,openingBase,openingHands,chooser]
    simp [ord]
    change BidReach g (openingBase h .one)
    rw [eq]
    exact BidReach.refl _

/-- Every valid live opening with either zero or one recorded card can be
replayed from a valid original deal, including both eleven openings and all
accepted ordinary bid values. -/
theorem replay_opening {h : Hand} (v : Valid h) (rounds : h.rounds = [])
    (ph : h.phase = .play ∨ ∃ p, h.phase = .decision p) :
    ∃ d s t cs, champion s = none ∧ Valid (deal d s t cs) ∧ BidReach (deal d s t cs) h := by
  have act : ∃ p, h.actor = some p := by
    rcases ph with play|⟨p,dec⟩
    · exact ⟨h.cardTurn,by simp [Hand.actor,play]⟩
    · exact ⟨p,by simp [Hand.actor,dec]⟩
  obtain ⟨p,actor⟩ := act
  obtain ⟨live,terms,_⟩ := status_live v.status actor
  obtain ⟨good,start⟩ := opening_base_deal h rounds v live
  refine ⟨h.dealer,h.score,h.turnup,openingHands h,live,good,?_⟩
  rcases ph with play|⟨p,dec⟩
  · cases sp : eleven h.score
    · simp [sp] at start
      let b := openingBase h .one
      have bd := opening_base_distinct h rounds v .one
      simp [Hand.liveTerms,play,sp] at terms
      cases l : h.lead with
      | none =>
        have last : h.last = openingLast b.cardTurn h.stake := by
          split at terms
          · rename_i eq
            simp [eq,openingLast,terms]
          · have eq : b.cardTurn = h.cardTurn := by simp [b,openingBase,Hand.cardTurn,Hand.leader,l]
            rw [eq]
            simpa [Hand.openingAccepted,Hand.unplayed,rounds,l] using terms.2
        have path := replay_accepted b rfl sp bd rfl rfl h.stake
        have eq : { b with stake := h.stake, last := openingLast b.cardTurn h.stake } = h := by
          rw [← last]
          cases h
          simp_all [b,openingBase,openingHands]
        exact start.trans (eq ▸ path)
      | some a =>
        have oc := opening_card h rounds v a l .one
        change a.card ∈ b.hands b.cardTurn ∧
          b.put b.cardTurn a.card false = { h with phase := .play, stake := .one, last := none } at oc
        by_cases isOne : h.stake = .one
        · have la : h.last = none := by simpa [isOne] using terms
          have eq : b.put b.cardTurn a.card false = h := by
            rw [oc.2]
            cases h
            simp_all
          exact start.trans (BidReach.single (eq ▸ play_card b a.card rfl bd oc.1))
        · simp [isOne] at terms
          have someLast : h.last.isSome = true := terms.1
          obtain ⟨raiser,la⟩ : ∃ q, h.last = some q := by cases e : h.last <;> simp_all
          have path := replay_accepted_two_turns b rfl sp bd rfl rfl rfl a.card oc.1 h.stake isOne raiser
          have eq : { (b.put b.cardTurn a.card false) with stake := h.stake, last := some raiser } = h := by
            rw [oc.2,← la]
            cases h
            simp_all
          rw [eq] at path
          exact start.trans path
    · simp [sp] at start
      simp [Hand.liveTerms,play,sp] at terms
      let b := openingBase h .three
      cases l : h.lead with
      | none =>
        have eq : b = h := by
          cases h
          simp_all [b,openingBase,openingHands]
        exact eq ▸ start
      | some a =>
        have oc := opening_card h rounds v a l .three
        change a.card ∈ b.hands b.cardTurn ∧
          b.put b.cardTurn a.card false = { h with phase := .play, stake := .three, last := none } at oc
        have eq : b.put b.cardTurn a.card false = h := by
          rw [oc.2]
          cases h
          simp_all
        exact start.trans (BidReach.single (eq ▸ play_card b a.card rfl (opening_base_distinct h rounds v .three) oc.1))
  · simp [Hand.liveTerms,dec] at terms
    rcases terms with ⟨⟨⟨⟨chooser,stake⟩,last⟩,_⟩,lead⟩
    have notBoth : ¬(h.score true = 11 ∧ h.score false = 11) := by
      intro both
      simp [Truco.Engine.chooser,both.1,both.2] at chooser
    have eq : deal h.dealer h.score h.turnup (openingHands h) = h := by
      cases h
      simp_all [deal,openingHands]
    rw [eq]
    exact BidReach.refl _

end Truco.Engine
