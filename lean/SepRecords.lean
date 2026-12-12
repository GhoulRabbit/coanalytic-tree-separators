import SepCompare
import Mathlib.Logic.Equiv.List

/-!
# A closed certificate for the result of the comparison game

The code 0 means that the player to move has no winning child. A
positive code i+1 records the least winning child. Extra coordinates
will carry independent optional paths of the second tree.
-/
namespace TreeSep
noncomputable section

def Least (P : ℕ → Prop) (u : ℕ) :=
  (∀ i, P i → 0 < u ∧ u ≤ i+1) ∧ (∀ i, u = i+1 → P i)

def select (P : ℕ → Prop) : ℕ := by
  classical
  exact if h : ∃ i, P i then Nat.find h + 1 else 0

theorem selected (P : ℕ → Prop) : Least P (select P) := by
  classical
  by_cases h : ∃ i, P i
  · rw [select,dif_pos h]
    refine ⟨fun i hi => ⟨Nat.succ_pos _,Nat.succ_le_succ (Nat.find_min' h hi)⟩,?_⟩
    intro i eq
    rw [← Nat.succ.inj eq]
    exact Nat.find_spec h
  rw [select,dif_neg h]
  exact ⟨fun i hi => (h ⟨i,hi⟩).elim,fun i eq => (Nat.succ_ne_zero _ eq.symm).elim⟩

theorem Least.none {P : ℕ → Prop} {u : ℕ} (h : Least P u) :
    u = 0 ↔ ∀ i, ¬P i := by
  constructor
  · intro eq i hi
    exact (Nat.ne_of_gt (h.1 i hi).1) eq
  intro bad
  cases u with
  | zero => rfl
  | succ i => exact (bad i (h.2 i rfl)).elim

theorem Least.unique {P Q : ℕ → Prop} {u v : ℕ} (h : Least P u) (g : Least Q v)
    (eq : ∀ i, P i ↔ Q i) : u = v := by
  cases u with
  | zero =>
    exact (g.none.mpr fun i hi => (h.none.mp rfl) i ((eq i).mpr hi)).symm
  | succ i =>
    have le := g.1 i ((eq i).mp (h.2 i rfl))
    cases v with
    | zero => omega
    | succ j =>
      have ge := h.1 j ((eq j).mpr (g.2 j rfl))
      omega

abbrev Key := (Node × Node) ⊕ (Node × Node) ⊕ ℕ ⊕ (ℕ × ℕ)
def loc : Key ≃ ℕ := Denumerable.eqv Key

def L (x y : Node) := loc (.inl (x,y))
def R (x y : Node) := loc (.inr (.inl (x,y)))
def tag (i : ℕ) := loc (.inr (.inr (.inl i)))
def cell (i j : ℕ) := loc (.inr (.inr (.inr (i,j))))
def lane (f : Real) (i : ℕ) : Real := fun j => f (cell i j)
def win (f : Real) : Rel := fun x y => f (R x y) = 0

def Play (A B : Tree) (f : Real) :=
  (∀ x y, Least (fun i => A (next x i) ∧ f (R (next x i) y) = 0) (f (L x y))) ∧
  (∀ x y, Least (fun j => B (next y j) ∧ f (L x (next y j)) = 0) (f (R x y)))

def Extra (B : Tree) (f : Real) :=
  ∀ i, (f (tag i) = 0 → ∀ j, f (cell i j) = 0) ∧ (f (tag i) ≠ 0 → Path B (lane f i))

def Cert (A B : Tree) (f : Real) := Play A B f ∧ win f [] [] ∧ Extra B f

variable {A B : Tree} {f g : Real}

theorem Play.left_zero (h : Play A B f) (x y : Node) :
    f (L x y) = 0 ↔ ¬Move A (win f) x y := by
  rw [(h.1 x y).none]
  exact not_exists.symm

theorem Play.fixed (h : Play A B f) : Fixed A B (win f) := by
  intro x y
  rw [win,(h.2 x y).none,Round]
  constructor
  · intro bad j b
    by_contra miss
    exact bad j ⟨b,(h.left_zero _ _).mpr miss⟩
  exact fun move j e => (h.left_zero _ _).mp e.2 (move j e.1)

theorem Play.unique (a : Down A) (b : Down B) (wf : WF A ∨ WF B)
    (h : Play A B f) (k : Play A B g) :
    (∀ x y, f (L x y) = g (L x y)) ∧ ∀ x y, f (R x y) = g (R x y) := by
  have e := Fixed.unique a b wf h.fixed k.fixed
  have left (x y : Node) : f (L x y) = g (L x y) := by
    apply Least.unique (h.1 x y) (k.1 x y)
    intro i
    change A (next x i) ∧ win f (next x i) y ↔ A (next x i) ∧ win g (next x i) y
    rw [e]
  exact ⟨left,fun x y => Least.unique (h.2 x y) (k.2 x y)
    (fun j => by rw [left])⟩

def assign (l r : Node → Node → ℕ) (a : Real) (v : ℕ → Real) : Real :=
  fun n => match loc.symm n with
    | .inl (x,y) => l x y
    | .inr (.inl (x,y)) => r x y
    | .inr (.inr (.inl i)) => a i
    | .inr (.inr (.inr (i,j))) => v i j

@[simp] theorem setL (l r a v x y) : assign l r a v (L x y) = l x y := by
  simp [assign,L]
@[simp] theorem setR (l r a v x y) : assign l r a v (R x y) = r x y := by
  simp [assign,R]
@[simp] theorem setTag (l r a v i) : assign l r a v (tag i) = a i := by
  simp [assign,tag]
@[simp] theorem setCell (l r a v i j) : assign l r a v (cell i j) = v i j := by
  simp [assign,cell]

theorem all_keys (h : ∀ x y, f (L x y) = g (L x y))
    (k : ∀ x y, f (R x y) = g (R x y)) (a : ∀ i, f (tag i) = g (tag i))
    (b : ∀ i j, f (cell i j) = g (cell i j)) : f = g := by
  funext n
  obtain ⟨u,rfl⟩ := loc.surjective n
  rcases u with ⟨x,y⟩ | ⟨x,y⟩ | i | ⟨i,j⟩
  · exact h x y
  · exact k x y
  · exact a i
  exact b i j

theorem Cert.unique (a : Down A) (b : Down B) (wf : WF B)
    (h : Cert A B f) (k : Cert A B g) : f = g := by
  have eq := Play.unique a b (.inr wf) h.1 k.1
  have zero {p : Real} (e : Extra B p) (i : ℕ) : p (tag i) = 0 :=
    by_contra fun ne => wf ⟨_,(e i).2 ne⟩
  exact all_keys eq.1 eq.2 (fun i => (zero h.2.2 i).trans (zero k.2.2 i).symm)
    (fun i j => ((h.2.2 i).1 (zero h.2.2 i) j).trans ((k.2.2 i).1 (zero k.2.2 i) j).symm)

end
end TreeSep

#print axioms TreeSep.selected
#print axioms TreeSep.Least.none
#print axioms TreeSep.Least.unique
#print axioms TreeSep.Play.left_zero
#print axioms TreeSep.Play.fixed
#print axioms TreeSep.Play.unique
#print axioms TreeSep.setL
#print axioms TreeSep.setR
#print axioms TreeSep.setTag
#print axioms TreeSep.setCell
#print axioms TreeSep.all_keys
#print axioms TreeSep.Cert.unique
