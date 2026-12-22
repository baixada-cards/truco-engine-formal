import Truco.RustApi

/-! The serializers are arbitrary functions. Game mutations precede the
conversion to Value, so serialization failure cannot undo a successful move. -/
namespace Truco.ValueAudit
open Engine RustApi RustMatchModel RustViews
variable {V : Type}

inductive Failure where
  | engine (e : Error)
  | serialization

def convert {α : Type} (serialize : α → Option V) : Except Error α → Except Failure V
  | .error e => .error (.engine e)
  | .ok r => match serialize r with
    | none => .error .serialization
    | some value => .ok value

def applyValue (serialize : ActionResult → Option V) (x : State) (a : Action) :
    Except Failure V × State :=
  let (r,y) := commit x (applyCurrent x a)
  (convert serialize r,y)

theorem action_value (serialize : ActionResult → Option V) (g : Game) (v : g.valid)
    (a : Action) :
    applyValue serialize (encode g) a =
      (convert serialize (commit g (currentSpec g a)).1,
        encode (commit g (currentSpec g a)).2) := by
  simp only [applyValue,current_call g v,RustSession.liftPair]

theorem action_error (serialize : ActionResult → Option V) (g : Game) (v : g.valid)
    (a : Action) (e : Error) (err : g.stepCurrent a = .error e) :
    applyValue serialize (encode g) a = (.error (.engine e),encode g) := by
  rw [action_value serialize g v]
  simp [currentSpec,err,Except.map,commit,convert]

theorem conversion_error (serialize : ActionResult → Option V) (g : Game) (v : g.valid)
    (a : Action) (p : Seat) (y : Game) (ok : g.stepCurrent a = .ok (p,y))
    (fail : serialize (p,matchRecord y) = none) :
    applyValue serialize (encode g) a = (.error .serialization,encode y) := by
  rw [action_value serialize g v]
  simp [currentSpec,ok,Except.map,commit,convert,fail]

theorem hand_value (serialize : PublicHand → Option V) (h : Hand) (v : Valid h) :
    convert serialize (.ok (rustPublic h (RustTransitionModel.cached h))) =
      convert serialize (.ok (publicRecord h.publicView)) := by rw [hand_public h v]

theorem export_value {E : Type} (serialize : SavedGame → Except E V) (g : Game) (v : g.valid) :
    serialize (exportState (encode g)) = serialize g.save := by rw [export_eq g v]

theorem menu_value (serialize : List Action → Option V) (g : Game) (v : g.valid) :
    convert serialize (legalCurrent (encode g)) = convert serialize (g.queryCurrent false) := by
  rw [legal_current_eq g v]

theorem player_value (serialize : PrivateMatch → Option V) (g : Game) (v : g.valid) (id : Nat) :
    convert serialize (playerView (encode g) id) =
      convert serialize ((g.playerViewFor id).map repackagePrivate) := by rw [player_eq g v id]

end Truco.ValueAudit
