import Truco.VerifiedSources
namespace Truco.VerifiedSchema
open Lean RustWire.Shape

/-! Structural serde semantics for record and sequence adaptation. Missing
required fields in objects are subsequently rejected by the field decoder.
A positional record may omit only a suffix with defaults. -/
def acceptsSize : List Field → Nat → Prop
  | [], n => n = 0
  | f :: fs, 0 => f.required = false ∧ acceptsSize fs 0
  | _ :: fs, n+1 => acceptsSize fs n

def minimum : List Field → Nat
  | [] => 0
  | f :: fs => if f.required || minimum fs != 0 then minimum fs + 1 else 0

theorem arity (fs : List Field) (n : Nat) :
    acceptsSize fs n ↔ minimum fs ≤ n ∧ n ≤ fs.length := by
  induction fs generalizing n with
  | nil => simp [acceptsSize, minimum]
  | cons f fs ih =>
    cases n <;> cases b : f.required <;>
      simp [acceptsSize, minimum, ih, b] <;> split <;> omega

abbrev Adapt := Json → Json
abbrev Obj := RBNode String (fun _ => Json)

def positional (decode : Ty → Adapt) : List Field → List Json → List (String × Json)
  | f :: fields', x :: xs => (f.key,decode f.ty x) :: positional decode fields' xs
  | _, _ => []

def named (decode : Ty → Adapt) (original : Obj) : List Field → Obj → Obj
  | [], acc => acc
  | f :: fs, acc =>
    let next := match original.find compare f.key with
      | none => acc
      | some x => acc.insert compare f.key (decode f.ty x)
    named decode original fs next

noncomputable def interpret (decode : Ty → Adapt) (fs : List Field) : Adapt := by
  classical
  exact fun j => match j with
    | .obj xs => .obj (named decode xs fs xs)
    | .arr xs =>
      if acceptsSize fs xs.size then Json.mkObj (positional decode fs xs.toList) else j
    | _ => j

def plan (decode : Ty → Adapt) (fs : List Field) :=
  fs.map fun f => (f.key,decode f.ty)

theorem positional_eq (decode : Ty → Adapt) (fs : List Field) (xs : List Json) :
    ((plan decode fs).zip xs).map (fun ((key,f),v) => (key,f v)) =
      positional decode fs xs := by
  induction fs generalizing xs with
  | nil => rfl
  | cons f fs ih => cases xs <;> simp [plan,positional] at * <;> exact ih _

theorem named_eq (decode : Ty → Adapt) (fs : List Field) (orig acc : Obj) :
    (plan decode fs).foldl (fun a (key,f) =>
      match orig.find compare key with
      | some v => a.insert compare key (f v)
      | none => a) acc = named decode orig fs acc := by
  induction fs generalizing acc with
  | nil => rfl
  | cons f fs ih =>
    simp only [plan,List.map_cons,List.foldl_cons,named] at *
    cases orig.find compare f.key <;> exact ih _

theorem lower_record (d : Ty → Adapt) (fs : List Field) :
    record (minimum fs) (plan d fs) = interpret d fs := by
  funext j
  cases j <;> try rfl
  · rename_i xs
    simp only [record,interpret,arity,positional_eq]
    have len : (plan d fs).length = fs.length := List.length_map _
    simp [len]
  · rename_i xs; exact congrArg Json.obj (named_eq d fs xs xs)

def lowerTy (env : Name → Adapt) : Ty → Adapt
  | .named n => env n
  | .vec n _ => arrayOf (env n)
  | .opt ty => lowerTy env ty
  | .rank | .suit | .visibility | .decision => unitVariant
  | _ => id

def compile (schema : Name → List Field) : Nat → Name → Adapt
  | 0, _ => id
  | n+1, name => record (minimum (schema name)) (plan (lowerTy (compile schema n)) (schema name))

noncomputable def semantics (schema : Name → List Field) : Nat → Name → Adapt
  | 0, _ => id
  | n+1, name => interpret (lowerTy (semantics schema n)) (schema name)

theorem compile_correct (schema : Name → List Field) (fuel : Nat) :
    compile schema fuel = semantics schema fuel := by
  induction fuel with
  | zero => rfl
  | succ n ih => funext name; rw [compile, semantics, ih, lower_record]

/-- Six levels cover MatchState → EngineState → GameState → CompletedRound
→ PlayedCard → Card. No recursive reference remains at this depth. -/
private theorem expand (schema : Name → List Field) (n : Nat) (x : Name) :
    compile schema (n+1) x = record (minimum (schema x))
      (plan (lowerTy (compile schema n)) (schema x)) := rfl

set_option maxHeartbeats 1500000
theorem match_eq (extra : Nat) : compile fields (extra+6) .matchState = asMatchState := by
  simp only [Nat.add_succ, Nat.add_zero, expand, fields, plan, List.map_cons, List.map_nil, lowerTy]
  rfl

theorem game_eq (extra : Nat) : compile fields (extra+5) .gameState = asGameState := by
  simp only [Nat.add_succ, Nat.add_zero, expand, fields, plan, List.map_cons, List.map_nil, lowerTy]
  rfl

end Truco.VerifiedSchema
