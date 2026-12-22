import Truco.RustValidationExtracted

namespace Truco.RustValidationExtracted
open Engine RustExtracted RustValidator RustEquivalence

set_option maxHeartbeats 2000000
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Execute the extracted checks in Rust's order and retain the first error. -/
noncomputable def runChecks : List Check → Except Error Unit
  | [] => .ok ()
  | (p,e) :: rest => if p then runChecks rest else .error e

def passes : List Check → Prop
  | [] => True
  | (p,_) :: rest => p ∧ passes rest

def invalidOnly : List Check → Prop
  | [] => True
  | (_,e) :: rest => e = .invalidState ∧ invalidOnly rest

@[simp] private theorem passes_append (a b : List Check) : passes (a ++ b) ↔ passes a ∧ passes b := by
  induction a with
  | nil => simp [passes]
  | cons x a ih => rcases x with ⟨p,e⟩; simp [passes,ih,and_assoc]

@[simp] private theorem invalid_append (a b : List Check) : invalidOnly (a ++ b) ↔ invalidOnly a ∧ invalidOnly b := by
  induction a with
  | nil => simp [invalidOnly]
  | cons x a ih => rcases x with ⟨p,e⟩; simp [invalidOnly,ih,and_assoc]

private theorem run_append (a b : List Check) :
    runChecks (a ++ b) = (runChecks a).bind fun _ => runChecks b := by
  classical
  induction a with
  | nil => rfl
  | cons x a ih =>
    rcases x with ⟨p,e⟩
    by_cases z : p <;> simp [runChecks,z,ih,Except.bind]

private theorem run_invalid (l : List Check) (all : invalidOnly l) :
    runChecks l = if passes l then .ok () else .error .invalidState := by
  classical
  induction l with
  | nil => simp [passes,runChecks]
  | cons x l ih =>
    rcases x with ⟨p,e⟩
    simp only [invalidOnly] at all
    by_cases z : p <;> simp [runChecks,passes,z,all.1,ih all.2]

private theorem leaders_contents (turn : Rank) (leader : Seat) (rs : List Round) :
    leaders leader rs ∧ (∀ r ∈ rs, roundContent turn r) ↔ chain turn leader rs := by
  induction rs generalizing leader with
  | nil => simp [leaders,chain]
  | cons r rs ih =>
    simp [leaders,chain,and_assoc,and_left_comm,and_comm,← ih _]

def leadValid (h : Hand) (leader : Seat) : Prop := ∀ a ∈ h.lead.toList, a.player = leader

def scoreValid (h : Hand) : Prop := (∀ p, h.score p ≤ 12) ∧ ¬ (h.score true = 12 ∧ h.score false = 12)

private theorem lead_match (h : Hand) (leader : Seat) :
    passes (match h.lead with | some p => [(¬ (p.player ≠ leader), .invalidState)] | none => []) ↔
    leadValid h leader := by
  cases e : h.lead <;> simp [passes,leadValid,e]

private theorem no_two_pending (h : Hand) : ¬ (decision h ≠ none ∧ pending h ≠ none) := by
  cases e : h.phase <;> simp [decision,pending,e]

private theorem shared_pass (h : Hand) (leader : Seat) (expected : leader = expectedLeader h.dealer h.rounds) :
    passes (sharedChecks h) ∧ leadValid h leader ↔ boardChecks h ∧ scoreValid h := by
  have pendingOK := no_two_pending h
  simp only [sharedChecks,scoreChecks,passes_append,passes,not_false_eq_true,not_or,not_and,
    pendingOK,true_and,and_true,scoreValid,boardChecks,firstVisible,leadValid,expected]
  simp [Nat.not_lt, and_assoc]
  constructor
  · rintro ⟨st,sf,both,len,contents,prior,leaderOK,visible,noTurnup,faces,ids,cf,ct,lead⟩
    exact ⟨len,(leaders_contents _ _ _).mp ⟨leaderOK,contents⟩,visible,noTurnup,faces,ids,cf,ct,prior,lead,sf,st,both⟩
  · rintro ⟨len,chainOK,visible,noTurnup,faces,ids,cf,ct,prior,lead,sf,st,both⟩
    obtain ⟨leaderOK,contents⟩ := (leaders_contents _ _ _).mpr chainOK
    exact ⟨st,sf,both,len,contents,prior,leaderOK,visible,noTurnup,faces,ids,cf,ct,lead⟩

private theorem next_points_test (a b : Stake) : nextRaise a.points = some b.points ↔ a.next = some b := by
  cases a <;> cases b <;> decide

private theorem live_pre_pass (h : Hand) (leader : Seat) (live : h.winner = none) :
    passes (livePrechecks h leader) ↔ scoreWinner h.score = none ∧
      liveBidding h ∧ leader = expectedLeader h.dealer h.rounds ∧ leadValid h leader := by
  cases ph : h.phase
  · by_cases a : h.score true = 11 <;> by_cases b : h.score false = 11 <;>
      cases k : h.stake <;> cases l : h.lead <;> cases last : h.last <;>
      simp [livePrechecks,passes,decision,pending,ph,bareLiveBidding,liveBidding,
        RustExtracted.eleven,bothEleven,startingValue,decisionPlayer,a,b,leadValid,and_assoc,
        RustValidator.accepted,acceptedRaisers,openingLast,stakeIndex,Stake.points,k,l,last] <;>
      try split <;> simp_all [and_assoc,and_comm,and_left_comm]
  · rename_i p
    by_cases a : h.score true = 11 <;> by_cases b : h.score false = 11 <;>
      cases k : h.stake <;> cases l : h.lead <;>
      simp [livePrechecks,passes,decision,pending,ph,bareLiveBidding,liveBidding,
        RustExtracted.eleven,bothEleven,startingValue,decisionPlayer,a,b,leadValid,and_assoc,and_comm,and_left_comm,Stake.points,k,l]
  · rename_i o
    by_cases a : h.score true = 11 <;> by_cases b : h.score false = 11 <;>
      cases l : h.lead <;>
      simp [livePrechecks,passes,decision,pending,ph,bareLiveBidding,liveBidding,
        RustExtracted.eleven,bothEleven,startingValue,decisionPlayer,a,b,leadValid,and_assoc,l]
    all_goals
      intro score
      constructor
      · intro facts
        simp_all [and_assoc,and_comm,and_left_comm,eq_comm] <;> exact facts.1.symm.trans facts.2.2.1
      · intro facts
        have step : o.previous.next = some o.target := by
          exact (next_points_test o.previous o.target).mp facts.2.1
        have le : h.stake.points ≤ o.previous.points := by
          obtain ⟨last,_,mem⟩ := facts.2.2.1
          exact ((pending_offers h.stake o.previous o.target last (RustTransitionModel.ordinaryTurn h) o.bySeat step).mp mem).2.1
        have ne : nextRaise o.previous.points ≠ none := by rw [facts.2.1]; simp
        simpa [le,ne,and_assoc,and_comm,and_left_comm,eq_comm] using facts
  · simp [Hand.winner,ph] at live

private theorem shared_invalid (h : Hand) : invalidOnly (sharedChecks h) := by
  simp [sharedChecks,scoreChecks,invalidOnly]

private theorem pre_invalid (h : Hand) (leader : Seat) : invalidOnly (livePrechecks h leader) := by
  cases ph : h.phase <;> cases l : h.lead <;>
    simp [livePrechecks,invalidOnly,pending,decision,ph,l] <;>
    repeat' split <;> simp [invalidOnly]

private theorem next_eq (h : Hand) (leader : Seat) (live : h.winner = none)
    (eq : leader = expectedLeader h.dealer h.rounds) :
    nextFromFields h leader = RustTransitionModel.nextPlayer h := by
  cases ph : h.phase <;> cases l : h.lead <;>
    simp [nextFromFields,decision,pending,ph,l,eq,RustTransitionModel.nextPlayer,RustTransitionModel.ordinaryTurn,
      RustTransitionModel.ordinaryLeader,Hand.winner] at *

private theorem live_prefix_pass (h : Hand) (leader : Seat) (live : h.winner = none) :
    passes (sharedChecks h ++ livePrechecks h leader) ↔ boardChecks h ∧ scoreValid h ∧
      leader = expectedLeader h.dealer h.rounds ∧ scoreWinner h.score = none ∧ liveBidding h := by
  rw [passes_append,live_pre_pass h leader live]
  constructor
  · rintro ⟨shared,score,bidding,eq,lead⟩
    obtain ⟨board,scores⟩ := (shared_pass h leader eq).mp ⟨shared,lead⟩
    exact ⟨board,scores,eq,score,bidding⟩
  · rintro ⟨board,scores,eq,score,bidding⟩
    obtain ⟨shared,lead⟩ := (shared_pass h leader eq).mpr ⟨board,scores⟩
    exact ⟨shared,score,bidding,eq,lead⟩

private theorem finish_invalid (h : Hand) (leader : Seat) (next winner : Option Seat) (w : Seat) :
    invalidOnly (finishedChecks h leader next winner w) := by
  cases l : h.lead <;> cases v : originalWinner h h.rounds <;>
    simp [finishedChecks,invalidOnly,shared_invalid,l,v]

private theorem finish_pass (h : Hand) (leader : Seat) (next winner : Option Seat) (w : Seat)
    (phase : h.phase = .done w) : passes (finishedChecks h leader next winner w) ↔
    boardChecks h ∧ scoreValid h ∧ leader = expectedLeader h.dealer h.rounds ∧ next = none ∧
      (originalWinner h h.rounds).all (· == w) = true ∧
      ((originalWinner h h.rounds).isNone || h.lead.isNone) = true ∧
      finishedBidding h w ∧ winner = scoreWinner h.score := by
  by_cases eq : leader = expectedLeader h.dealer h.rounds
  · have sharedLemma := shared_pass h leader eq
    cases l : h.lead <;> cases result : originalWinner h h.rounds <;>
      simp [leadValid,l] at sharedLemma <;>
      simp [finishedChecks,passes,decision,pending,phase,l,result,eq,and_assoc,and_comm,and_left_comm]
    · simp [sharedLemma,and_assoc,and_comm,and_left_comm]
    · simp [sharedLemma,and_assoc,and_comm,and_left_comm]
    · rw [eq] at sharedLemma
      intro _
      constructor
      · rintro ⟨actor,win,shared,finish⟩
        obtain ⟨board,scores⟩ := sharedLemma.mp ⟨shared,actor⟩
        exact ⟨win,scores,board,finish⟩
      · rintro ⟨win,scores,board,finish⟩
        obtain ⟨shared,actor⟩ := sharedLemma.mpr ⟨board,scores⟩
        exact ⟨actor,win,shared,finish⟩
  · cases l : h.lead <;> cases result : originalWinner h h.rounds <;>
      simp [finishedChecks,passes,decision,pending,phase,l,result,eq]

/-- End-to-end equality of the extracted ordered checks and the independently
verified Rust validator model. Every first error (including handOver) is kept. -/
theorem extracted_checks (h : Hand) (leader : Seat) (next winner : Option Seat) :
    runChecks (exportedChecks h leader next winner) = RustValidator.validateNormalized h leader next winner := by
  classical
  cases phase : h.phase with
  | done w =>
    simp only [exportedChecks,Hand.winner,phase]
    rw [run_invalid _ (finish_invalid h leader next winner w),finish_pass h leader next winner w phase]
    unfold RustValidator.validateNormalized scoreValid
    by_cases board : boardChecks h <;> by_cases st : h.score true ≤ 12 <;> by_cases sf : h.score false ≤ 12 <;>
      by_cases both : h.score true = 12 ∧ h.score false = 12 <;>
      by_cases eq : leader = expectedLeader h.dealer h.rounds <;> simp [board,st,sf,both,eq,phase]
  | play | decision | pending =>
    have notDone : h.winner = none := by simp [Hand.winner,phase]
    have rearranged : exportedChecks h leader next winner =
        (sharedChecks h ++ livePrechecks h leader) ++
        (liveVerdictChecks h ++ liveNextChecks h leader next ++
          [(¬ (scoreWinner h.score ≠ none ∨ winner ≠ none), .invalidState)]) := by
      simp [exportedChecks,Hand.winner,phase,liveChecks,List.append_assoc]
    rw [rearranged,run_append,run_invalid _ ((invalid_append _ _).mpr ⟨shared_invalid h,pre_invalid h leader⟩),live_prefix_pass h leader notDone]
    by_cases good : boardChecks h ∧ scoreValid h ∧ leader = expectedLeader h.dealer h.rounds ∧ scoreWinner h.score = none ∧ liveBidding h
    · obtain ⟨board,scores,eq,score,bidding⟩ := good
      have nextEq := next_eq h leader notDone eq
      simp only [board,scores,eq,score,bidding,and_true,↓reduceIte,Except.bind]
      simp [liveVerdictChecks,liveNextChecks,runChecks,nextEq,RustValidator.validateNormalized,
        board,scores.1,scores.2,eq,score,bidding,phase]
      split <;> simp_all
      by_cases turn : next = RustTransitionModel.nextPlayer h <;> by_cases win : winner = none <;> simp [turn,win]
    · simp only [good,↓reduceIte,Except.bind]
      unfold RustValidator.validateNormalized
      by_cases reject : ¬ boardChecks h ∨ ¬ (∀ p, h.score p ≤ 12) ∨ (h.score true = 12 ∧ h.score false = 12)
      · rw [if_pos reject]
      · have board : boardChecks h := by by_cases b : boardChecks h <;> simp_all
        have bounds : ∀ p, h.score p ≤ 12 := by by_cases b : ∀ p, h.score p ≤ 12 <;> simp_all
        have both : ¬ (h.score true = 12 ∧ h.score false = 12) := by intro b; exact reject (.inr (.inr b))
        simp only [reject,↓reduceIte]
        by_cases eq : leader = expectedLeader h.dealer h.rounds
        · have bad : scoreWinner h.score ≠ none ∨ ¬ liveBidding h := by
            by_cases s : scoreWinner h.score = none <;> by_cases b : liveBidding h <;> simp_all [scoreValid]
          simp [eq,phase,bad]
        · simp [eq]

end

end Truco.RustValidationExtracted
