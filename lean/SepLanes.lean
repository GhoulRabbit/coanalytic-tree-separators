import SepBase

/-!
# Diagonal products of countably many trees

Lane i waits for i+1 steps, then takes one step at every subsequent
level. A natural number packs any finite vector of simultaneous moves.
Each decoded symbol is bounded by the symbol that carried it.
-/
namespace TreeSep
namespace Lanes

def digit : ℕ → ℕ → ℕ
  | 0,t => t.unpair.1
  | i+1,t => digit i t.unpair.2

def pack : ℕ → Real → ℕ
  | 0,_ => 0
  | n+1,f => Nat.pair (f 0) (pack n (tail f))

theorem decode {n i : ℕ} (hi : i < n) (f : Real) : digit i (pack n f) = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [pack,digit]
    | succ i =>
      rw [pack,digit,Nat.unpair_pair]
      exact ih (by omega : i < n) (tail f)

theorem bound (i t : ℕ) : digit i t ≤ t := by
  induction i generalizing t with
  | zero => exact Nat.unpair_left_le t
  | succ i ih => exact (ih _).trans (Nat.unpair_right_le t)

def project (i : ℕ) (u : Node) := (u.drop (i+1)).map (digit i)
def run (i : ℕ) (f : Real) : Real := fun n => digit i (f (i+1+n))
def join (f : ℕ → Real) : Real := fun n => pack (n+1) (fun i => f i (n-(i+1)))

theorem merge (f : ℕ → Real) (i : ℕ) : run i (join f) = f i := by
  funext n
  unfold run join
  rw [decode (by omega : i < i+1+n+1)]
  simp

theorem size (u : Node) (i : ℕ) : (project i u).length = u.length-(i+1) := by
  simp [project]

theorem project_next (i : ℕ) (u : Node) (a : ℕ) (h : i+1 ≤ u.length) :
    project i (next u a) = next (project i u) (digit i a) := by
  simp [project,next,List.drop_append_of_le_length h]

theorem projected (f : Real) (i n : ℕ) :
    project i (pre f (i+1+n)) = pre (run i f) n := by
  induction n with
  | zero => simp [project]
  | succ n ih =>
    rw [← Nat.add_assoc,pre_succ,project_next _ _ _ (by simp),ih,pre_succ]
    rfl

theorem small_project {u : Node} {n : ℕ} (hu : Small u n) (i : ℕ) :
    Small (project i u) n := by
  refine ⟨by rw [size]; have := hu.1; omega,fun j hj => ?_⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
  exact lt_of_le_of_lt (bound i a) (hu.2 a (List.mem_of_mem_drop ha))

def product (B : ℕ → Tree) : Tree := fun u =>
  ∀ i, i+1 < u.length → B i (project i u)

variable {B : ℕ → Tree}

theorem product_down (down : ∀ i, Down (B i)) : Down (product B) := by
  intro x y h i hi
  have ok := h i (by simp; omega)
  rw [project,List.drop_append_of_le_length hi.le,List.map_append] at ok
  exact down i _ _ ok

theorem product_view {C : ℕ → Tree} {n : ℕ}
    (v : ∀ i < n, View (B i) (C i) n) :
    View (product B) (product C) n := by
  intro x hx
  have eq (i : ℕ) (h : i+1 < x.length) :=
    v i (by have := hx.1; omega) _ (small_project hx i)
  exact ⟨fun g i h => (eq i h).mp (g i h),fun g i h => (eq i h).mpr (g i h)⟩

theorem product_path (down : ∀ i, Down (B i)) {g : Real} (h : Path (product B) g)
    (i : ℕ) : Path (B i) (run i g) := by
  intro n
  have ok := h (i+1+(n+1)) i (by rw [pre_length]; omega)
  rw [projected,pre_succ,next] at ok
  exact down i _ _ ok

theorem path_product {f : ℕ → Real} (h : ∀ i, Path (B i) (f i)) :
    Path (product B) (join f) := by
  intro n i hi
  rw [pre_length] at hi
  have e := projected (join f) i (n-(i+1))
  rw [Nat.add_sub_of_le hi.le,merge] at e
  rw [e]
  exact h i _

theorem product_wf (down : ∀ i, Down (B i)) :
    WF (product B) ↔ ∃ i, WF (B i) := by
  constructor
  · intro w
    by_contra fail
    have p (i : ℕ) : ∃ f, Path (B i) f :=
      Classical.byContradiction (fun bad => fail ⟨i,bad⟩)
    choose f hf using p
    exact w ⟨_,path_product hf⟩
  rintro ⟨i,w⟩ ⟨g,h⟩
  exact w ⟨_,product_path down h i⟩

end Lanes
end TreeSep

#print axioms TreeSep.Lanes.decode
#print axioms TreeSep.Lanes.bound
#print axioms TreeSep.Lanes.merge
#print axioms TreeSep.Lanes.size
#print axioms TreeSep.Lanes.project_next
#print axioms TreeSep.Lanes.projected
#print axioms TreeSep.Lanes.small_project
#print axioms TreeSep.Lanes.product_down
#print axioms TreeSep.Lanes.product_view
#print axioms TreeSep.Lanes.product_path
#print axioms TreeSep.Lanes.path_product
#print axioms TreeSep.Lanes.product_wf
