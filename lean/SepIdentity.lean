import SepMany

/-!
# Including the output tree among the tests

A raw predicate on nodes need not be downward closed. Requiring every
prefix to be present is a retraction onto trees, preserving each view.
-/
namespace TreeSep
noncomputable section

def core (T : Tree) : Tree := fun x => ∀ u v, x = u ++ v → T u

theorem core_down (T : Tree) : Down (core T) := by
  rintro x y h u v rfl
  exact h u (v ++ y) (List.append_assoc _ _ _)

theorem core_eq {T : Tree} (t : Down T) : core T = T := by
  funext x
  exact propext ⟨fun h => h x [] (List.append_nil _).symm,fun h u v e => t u v (e ▸ h)⟩

theorem core_view {U T : Tree} {n : ℕ} (v : View U T n) : View (core U) (core T) n := by
  intro x hx
  have test (u w : Node) (e : x = u ++ w) : U u ↔ T u := by
    apply v
    subst x
    exact ⟨by have h := hx.1; simp at h; omega,
      fun i hi => hx.2 i (List.mem_append_left w hi)⟩
  exact ⟨fun h u w e => (test _ _ e).mp (h u w e), fun h u w e => (test _ _ e).mpr (h u w e)⟩

def identity (d : Data) : Data where
  A := d.A
  B := fun _ => core
  left := d.left
  right := fun _ => core_down
  first := d.first
  second := fun _ _ n => ⟨n,fun _ _ _ h => core_view h⟩

def includeSelf (D : ℕ → Data) : ℕ → Data
  | 0 => identity (D 0)
  | n+1 => D n

theorem identity_valid (d : Data) (z : Real) : (identity d).Valid z := by
  intro T t
  change (WF T → WF (core T)) ∧ (UB T → ¬WF (core T))
  rw [core_eq t]
  exact ⟨id,fun u w => w u.exists⟩

theorem include_valid {D : ℕ → Data} {z : Real} (h : ∀ i, (D i).Valid z) :
    ∀ i, (includeSelf D i).Valid z
  | 0 => identity_valid _ z
  | i+1 => h i

theorem include_source {D : ℕ → Data} {z : Real} :
    (∀ j, WF ((D j).A z)) ↔ ∀ j, WF ((includeSelf D j).A z) := by
  constructor
  · intro h j
    cases j with
    | zero => exact h 0
    | succ j => exact h j
  · exact fun h j => h (j+1)

end
end TreeSep

#print axioms TreeSep.core_down
#print axioms TreeSep.core_eq
#print axioms TreeSep.core_view
#print axioms TreeSep.identity_valid
#print axioms TreeSep.include_valid
#print axioms TreeSep.include_source
