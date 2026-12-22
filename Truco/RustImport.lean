import Truco.RustMatch
import Truco.RustNormalize
import Truco.ValidatorEquivalence

namespace Truco.RustMatch
open Engine RustEquivalence RustValidator

/-- Typed Engine::from_exported_state. The payload's seat, stake and phase
encodings have already been checked at the transport boundary. -/
noncomputable def fromExport (e : Export) : Except Error Hand :=
  (RustExtracted.normalizeTyped e.hand).bind fun h =>
    (validateNormalized h e.leader e.nextPlayer e.matchWinner).map fun _ => h

theorem from_export (e : Export) : fromExport e = restore e := by
  let test := fun h : Hand => (checked h e.leader e.nextPlayer e.matchWinner).map fun _ => h
  have invalid : ∀ h : Hand, h.shape ≠ true → test h = .error .invalidState := by
    intro h bad
    simp [test,checked,Hand.validate,bad,Bind.bind,Except.bind,Pure.pure,Except.pure,
      throw,throwThe,MonadExceptOf.throw,Except.map]
  have eq : fromExport e = (RustExtracted.normalizeTyped e.hand).bind test := by
    unfold fromExport
    cases n : RustExtracted.normalizeTyped e.hand with
    | error => rfl
    | ok h =>
      have norm : ∀ w, h.phase = .done w → h.stake = .one → h.last = none := by
        rw [normalize_result n]
        intro w done one
        change e.hand.phase = .done w at done
        change e.hand.stake = .one at one
        simp [Hand.normalize,done,one]
      simp only [Except.bind,validate_normalized _ _ _ _ norm,test]
  rw [eq,normalize_before_shape _ _ invalid]
  by_cases lead : e.leader = e.hand.normalize.leader <;>
    by_cases win : e.matchWinner = champion e.hand.normalize.score <;>
    cases check : e.hand.normalize.validate e.nextPlayer <;>
    simp [test,checked,restore,lead,win,check,Bind.bind,Except.bind,Except.map,Pure.pure,
      Except.pure,throw,throwThe,MonadExceptOf.throw]

noncomputable def load (x : SavedGame) := fromState fromExport x

theorem load_eq (x : SavedGame) : load x = (loadGame x).map encode :=
  from_state _ from_export x

/-- Any accepted Rust-model snapshot has a legal replay in both models.
The same initial scores, dealer and commands work for both. -/
theorem import_replay {x : SavedGame} {y : State} (ok : load x = .ok y) :
    ∃ g d s commands actual, loadGame x = .ok g ∧ y = encode g ∧
      initial d s = .ok (encode (.waiting d s)) ∧
      run (encode (.waiting d s)) commands = .ok (encode actual) ∧
      replay (.waiting d s) commands = .ok actual ∧ Reproduces actual g := by
  rw [load_eq] at ok
  cases e : loadGame x with
  | error => simp [e,Except.map] at ok
  | ok g =>
    simp [e,Except.map] at ok
    obtain ⟨d,s,cs,a,init,r,l,rel⟩ := accepted_replay e
    exact ⟨g,d,s,cs,a,rfl,ok.symm,init,r,l,rel⟩

end Truco.RustMatch
