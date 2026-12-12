import Mathlib.Logic.Denumerable
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Trees, infinite paths and finite observations

A node is a list of natural numbers. Observing a tree to precision n
means inspecting nodes of length less than n with every entry below n.
These finite boxes form a cofinal sequence of product neighbourhoods.
-/
namespace TreeSep

abbrev Real := ℕ → ℕ
abbrev Node := List ℕ
abbrev Tree := Node → Prop
abbrev Rel := Node → Node → Prop

def pre (a : Real) (n : ℕ) := (List.range n).map a
def next (x : Node) (i : ℕ) := x ++ [i]
def Down (T : Tree) := ∀ x y, T (x ++ y) → T x
def Path (T : Tree) (f : Real) := ∀ n, T (pre f n)
def WF (T : Tree) := ¬∃ f, Path T f
def UB (T : Tree) := ∃! f, Path T f
def Live (T : Tree) (x : Node) := ∃ f, ∀ n, T (x ++ pre f n)
def Same (a b : Real) (n : ℕ) := ∀ i < n, a i = b i
def Small (x : Node) (n : ℕ) := x.length < n ∧ ∀ i ∈ x, i < n
def View (T U : Tree) (n : ℕ) := ∀ x, Small x n → (T x ↔ U x)

@[simp] theorem pre_zero (a : Real) : pre a 0 = [] := rfl
@[simp] theorem pre_length (a : Real) (n : ℕ) : (pre a n).length = n := by simp [pre]
theorem pre_succ (a : Real) (n : ℕ) : pre a (n+1) = next (pre a n) (a n) := by
  simp [pre,List.range_succ,next]

def cons (x : ℕ) (a : Real) : Real
  | 0 => x
  | n+1 => a n

def tail (a : Real) := fun n => a (n+1)

theorem pre_head (a : Real) (n : ℕ) : pre a (n+1) = a 0 :: pre (tail a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pre_succ _ (n+1),ih,pre_succ]; rfl

theorem pre_cons (i : ℕ) (a : Real) (n : ℕ) : pre (cons i a) (n+1) = i :: pre a n :=
  pre_head _ _

theorem pre_prefix (f : Real) {n m : ℕ} (h : n ≤ m) : ∃ y, pre f m = pre f n ++ y := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ m h ih =>
    obtain ⟨y,e⟩ := ih
    exact ⟨y ++ [f m],by simp [pre_succ,e,next]⟩

theorem read_pre (f : Real) {i n : ℕ} (h : i < n) :
    (pre f n).getD i 0 = f i := by
  simp [pre,List.getD,List.getElem?_map,List.getElem?_range,h]

theorem same_iff {a b : Real} {n : ℕ} : Same a b n ↔ pre a n = pre b n := by
  constructor
  · intro h
    exact List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))
  intro e i hi
  rw [← read_pre a hi,← read_pre b hi,e]

theorem Small.up {x : Node} {n m : ℕ} (a : Small x n) (le : n ≤ m) : Small x m :=
  ⟨lt_of_lt_of_le a.1 le,fun i hi => lt_of_lt_of_le (a.2 i hi) le⟩

theorem small_at (x : Node) : ∃ n, Small x n := by
  refine ⟨max x.length (x.toFinset.sup id) + 1,by omega,fun i hi => ?_⟩
  have le : i ≤ x.toFinset.sup id := Finset.le_sup (f:=id) (List.mem_toFinset.mpr hi)
  omega

theorem View.cut {T U : Tree} {n m : ℕ} (v : View T U n) (le : m ≤ n) : View T U m :=
  fun x h => v x (h.up le)
theorem View.symm {T U : Tree} {n : ℕ} (v : View T U n) : View U T n :=
  fun x h => (v x h).symm
theorem View.trans {T U V : Tree} {n : ℕ} (v : View T U n) (w : View U V n) :
    View T V n := fun x h => (v x h).trans (w x h)
theorem View.self (T : Tree) (n : ℕ) : View T T n := fun _ _ => Iff.rfl

theorem Same.cut {a b : Real} {n m : ℕ} (v : Same a b n) (le : m ≤ n) : Same a b m :=
  fun i h => v i (lt_of_lt_of_le h le)
theorem Same.symm {a b : Real} {n : ℕ} (v : Same a b n) : Same b a n :=
  fun i h => (v i h).symm
theorem Same.trans {a b c : Real} {n : ℕ} (v : Same a b n) (w : Same b c n) :
    Same a c n := fun i h => (v i h).trans (w i h)
theorem Same.self (a : Real) (n : ℕ) : Same a a n := fun _ _ => rfl

theorem live_step {T : Tree} {x : Node} (h : Live T x) :
    ∃ i, T (next x i) ∧ Live T (next x i) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f 0,hf 1,tail f,fun n => ?_⟩
  simpa only [pre_head,next,List.append_assoc,List.singleton_append] using hf (n+1)

theorem live_root {T : Tree} : Live T [] ↔ ∃ f, Path T f := by
  simp [Live,Path]

end TreeSep

#print axioms TreeSep.pre_zero
#print axioms TreeSep.pre_length
#print axioms TreeSep.pre_succ
#print axioms TreeSep.pre_head
#print axioms TreeSep.pre_cons
#print axioms TreeSep.pre_prefix
#print axioms TreeSep.read_pre
#print axioms TreeSep.same_iff
#print axioms TreeSep.Small.up
#print axioms TreeSep.small_at
#print axioms TreeSep.View.cut
#print axioms TreeSep.View.symm
#print axioms TreeSep.View.trans
#print axioms TreeSep.View.self
#print axioms TreeSep.Same.cut
#print axioms TreeSep.Same.symm
#print axioms TreeSep.Same.trans
#print axioms TreeSep.Same.self
#print axioms TreeSep.live_step
#print axioms TreeSep.live_root
