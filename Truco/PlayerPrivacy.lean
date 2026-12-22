import Truco.Observation
import Truco.Interface
import Truco.VerifiedMenu
import Truco.RustAtomic

namespace Truco.Engine

/-- An observer sees the public phase and last raiser, plus their own cards. -/
def SameMenuView (h g : Hand) (p : Seat) : Prop :=
  h.playerView p = g.playerView p

private theorem menuFields {h g : Hand} {p : Seat} (v : SameMenuView h g p) :
    h.actor = g.actor ∧ h.phase = g.phase ∧ h.stake = g.stake ∧
    h.score = g.score ∧ h.rounds.isEmpty = g.rounds.isEmpty ∧
    h.hands p = g.hands p ∧ h.publicLast = g.publicLast := by
  have a := congrArg (fun x => x.1.actor) v
  have b := congrArg (fun x => x.1.phase) v
  have c := congrArg (fun x => x.1.stake) v
  have d := congrArg (fun x => x.1.score) v
  have e := congrArg (fun x => x.1.rounds.isEmpty) v
  have f := congrArg Prod.snd v
  have l := congrArg (fun x => x.1.last) v
  exact ⟨a,b,c,d,by
    change (h.rounds.map _).isEmpty = (g.rounds.map _).isEmpty at e
    cases eh : h.rounds <;> cases eg : g.rounds <;> simp_all,f,l⟩

/-- The public last-raiser normalization cannot change a live valid hand. -/
private theorem live_publicLast {h : Hand} {p : Seat} (v : Valid h)
    (act : h.actor = some p) : h.publicLast = h.last := by
  have terms := (status_live v.status act).2.1
  cases ph : h.phase with
  | pending o => simp [Hand.publicLast,ph]
  | done w => simp [Hand.actor,ph] at act
  | decision q =>
    simp [Hand.liveTerms,ph] at terms
    rcases terms with ⟨⟨⟨⟨_,stake⟩,last⟩,_⟩,_⟩
    simp [Hand.publicLast,ph,stake,last]
  | play =>
    cases k : h.stake <;> simp [Hand.publicLast,ph,k]
    simp [Hand.liveTerms,ph,k] at terms
    exact terms.2.symm

private theorem same_live_last {h g : Hand} {p : Seat} (v : SameMenuView h g p)
    (vh : Valid h) (vg : Valid g) (act : h.actor = some p) : h.last = g.last := by
  have fields := menuFields v
  rw [← live_publicLast vh act, ← live_publicLast vg (fields.1 ▸ act)]
  exact fields.2.2.2.2.2.2

/-- The menu includes resolved effects, so the same external card id selects
exactly the same private card for the observer. -/
theorem same_menu_choices {h g : Hand} {p : Seat} (v : SameMenuView h g p)
    (vh : Valid h) (vg : Valid g) : h.choices p = g.choices p := by
  obtain ⟨a,b,c,d,e,f,_⟩ := menuFields v
  by_cases act : h.actor = some p
  · have last := same_live_last v vh vg act
    have act' := a ▸ act
    simp only [Hand.choices,act,act',if_true,Hand.menu,bids,b,c,d,e,f,last]
  · have act' : g.actor ≠ some p := a ▸ act
    simp [Hand.choices,act,act']

theorem same_legal_strategic {h g : Hand} {p : Seat} (v : SameMenuView h g p)
    (vh : Valid h) (vg : Valid g) :
    h.legal p = g.legal p ∧ h.strategic p = g.strategic p := by
  simp only [Hand.strategic,Hand.legal,same_menu_choices v vh vg,true_and]

theorem same_menu_query {h g : Hand} {p : Seat} (v : SameMenuView h g p)
    (vh : Valid h) (vg : Valid g) (strategic : Bool) :
    h.query p strategic = g.query p strategic := by
  have a := (menuFields v).1
  simp only [Hand.query,Hand.strategic,Hand.legal,Hand.turnError,a,same_menu_choices v vh vg]

theorem same_menu_reject {h g : Hand} {p : Seat} (v : SameMenuView h g p)
    (vh : Valid h) (vg : Valid g) (action : Action) : h.reject p action = g.reject p action := by
  obtain ⟨a,b,c,d,e,_,_⟩ := menuFields v
  by_cases act : h.actor = some p
  · have last := same_live_last v vh vg act
    have act' := a ▸ act
    cases action <;> simp only [Hand.reject,act,act',ne_eq,not_true_eq_false,if_false,bids,b,c,d,e,last]
  · have act' : g.actor ≠ some p := a ▸ act
    simp [Hand.reject,Hand.turnError,act,act',a]

/-- Discard successful replacement states, while retaining each exact error.
For every attempted action the observer receives the same success/failure
and rejection reason in both hands. -/
theorem same_menu_step_status {h g : Hand} {p : Seat} (v : SameMenuView h g p)
    (vh : Valid h) (vg : Valid g) (action : Action) :
    (h.step p action).map (fun _ => ()) = (g.step p action).map (fun _ => ()) := by
  simp only [Hand.step,same_menu_choices v vh vg,same_menu_reject v vh vg]
  split <;> rfl

/-- The source-linked legal-action interpreter has the same independence
property on its valid typed state domain. -/
theorem source_same_menu {h g : Hand} {p : Seat} (v : SameMenuView h g p)
    (vh : Valid h) (vg : Valid g) :
    VerifiedMenu.checkedQuery VerifiedDispatch.engineSource VerifiedMenu.stateSource
      VerifiedMenu.rulesSource VerifiedOffer.librarySource h p =
    VerifiedMenu.checkedQuery VerifiedDispatch.engineSource VerifiedMenu.stateSource
      VerifiedMenu.rulesSource VerifiedOffer.librarySource g p := by
  rw [VerifiedMenu.source_query_full h p vh,VerifiedMenu.source_query_full g p vg,
    same_menu_query v vh vg false]

/-- The source-checked strategic filter has the same observation property. -/
theorem source_same_strategic_menu {h g : Hand} {p : Seat} (v : SameMenuView h g p)
    (vh : Valid h) (vg : Valid g) :
    RustAtomic.sourceStrategic h p = RustAtomic.sourceStrategic g p := by
  rw [RustAtomic.strategic_query h p vh,RustAtomic.strategic_query g p vg,
    same_menu_query v vh vg true]

/-- The parsed source dispatcher agrees on exact rejection errors and action
success status under the same observation assumptions. -/
theorem source_same_menu_step_status {h g : Hand} {p : Seat} (v : SameMenuView h g p)
    (vh : Valid h) (vg : Valid g) (a : Action) :
    ((VerifiedDispatch.parseProgram VerifiedDispatch.engineSource).map
      (fun ast => VerifiedDispatch.evalProgram ast h p a)).map
        (fun r => r.map (fun _ => ())) =
    ((VerifiedDispatch.parseProgram VerifiedDispatch.engineSource).map
      (fun ast => VerifiedDispatch.evalProgram ast g p a)).map
        (fun r => r.map (fun _ => ())) := by
  rw [VerifiedDispatch.source_step h p a vh,VerifiedDispatch.source_step g p a vg]
  exact congrArg some (same_menu_step_status v vh vg a)

/-- Even once the opponent replies to a concealed lead and it becomes a
completed round, changing the concealed card leaves the reply's result
and the replying player's subsequent observation unchanged. -/
theorem hidden_lead_reply (h : Hand) (empty : h.lead = none) (p : Seat)
    (a b c : Held) (down : Bool) :
    observe ((h.put p a true).put (!p) c down) (!p) =
      observe ((h.put p b true).put (!p) c down) (!p) := by
  let w := comparePlays h.turnup.rank ⟨p,a,true⟩ ⟨!p,c,down⟩
  have same : comparePlays h.turnup.rank ⟨p,b,true⟩ ⟨!p,c,down⟩ = w := rfl
  have first : comparePlays h.turnup.rank ⟨p,a,true⟩ ⟨!p,c,down⟩ = w := rfl
  let answer := outcome (!h.dealer) (h.rounds.map Round.winner ++ [w])
  have history : (((h.put p a true).put (!p) c down).plays.map Play.seen) =
      (((h.put p b true).put (!p) c down).plays.map Play.seen) := by
    simp [public_history]
  have nonempty (rs : List Round) (r : Round) : (rs ++ [r]).isEmpty = false := by
    cases rs <;> rfl
  cases eq : answer <;> unfold answer at eq <;>
    simp only [observe,Hand.table,history,Hand.put,empty,Hand.resolve,Hand.verdict,
      List.map_append,List.map_cons,List.map_nil,first,same,eq] <;>
    cases p <;> simp [Hand.close,Hand.publicView,Hand.publicLast,Hand.actor,Hand.cardTurn,Hand.leader,
      Round.next,List.getLast?_append,Hand.legal,Hand.choices,Hand.menu,bids,replace,
      Hand.plays,Round.plays,Play.seen,nonempty]

private def exampleCards : Hands :=
  fun p => if p then [⟨"a",⟨0,0⟩⟩,⟨"b",⟨1,0⟩⟩,⟨"c",⟨2,0⟩⟩]
    else [⟨"d",⟨3,0⟩⟩,⟨"e",⟨4,0⟩⟩,⟨"f",⟨5,0⟩⟩]

private def exampleDeal : Hand := deal false (fun _ => 0) ⟨6,0⟩ exampleCards
private def exampleCard : Held := ⟨"a",⟨0,0⟩⟩

private def openingOffer : Hand := exampleDeal.run true (.bid .one .three)
private def openingAccepted : Hand := openingOffer.run false (.resume .three)
private def openingFirst : Hand := openingAccepted.put true exampleCard false

private def leadFirst : Hand := exampleDeal.put true exampleCard false
private def leadOffer : Hand := leadFirst.run false (.bid .one .three)
private def leadAccepted : Hand := leadOffer.run true (.resume .three)

/-- Two genuine three-action histories from the same deal have different
raise eligibility and are distinguished by the observed last raiser alone.
In one the leader offered before playing. In the other the follower offered
after the lead. -/
theorem snapshot_without_last_insufficient :
    ∃ h g start : Hand,
      Valid start ∧ Trace start h 3 ∧ Trace start g 3 ∧
      ({ h.publicView with last := none }, h.hands false) =
        ({ g.publicView with last := none }, g.hands false) ∧
      h.playerView false ≠ g.playerView false ∧
      h.query false false ≠ g.query false false := by
  refine ⟨openingFirst,leadAccepted,exampleDeal,?_,?_,?_,rfl,?_,?_⟩
  · apply deal_valid (by intro p; decide) (by intro p; cases p <;> rfl)
    decide
  · exact .cons (p := true) (a := .raiseTo 3) (g := openingOffer) rfl
      (.cons (p := false) (a := .acceptRaise) (g := openingAccepted) rfl
        (.cons (p := true) (a := .card "a" false) rfl (.nil _)))
  · exact .cons (p := true) (a := .card "a" false) (g := leadFirst) rfl
      (.cons (p := false) (a := .raiseTo 3) (g := leadOffer) rfl
        (.cons (p := true) (a := .acceptRaise) rfl (.nil _)))
  · intro eq
    have impossible := congrArg (fun r => r.1.last) eq
    change some true = some false at impossible
    contradiction
  · intro eq
    have impossible := congrArg (fun r => match r with
      | .ok actions => actions.length | .error _ => 0) eq
    change 5 = 4 at impossible
    contradiction

end Truco.Engine
