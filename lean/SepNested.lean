import SepSplit

/-!
# The nested cylinders of a rich tree

A real chooses one child at each stage. The intersection is nonempty
because a tree contains every finite prefix realized by a branch.
-/
namespace TreeSep
noncomputable section
namespace Cut

variable {T : Tree} (r : Rich (Path T)) (c : Cut T)

def chain (f : Real) : ℕ → Cut T
  | 0 => c
  | n+1 => (scheme r (chain f n)).child (f n)

theorem grows (f : Real) (n : ℕ) :
    (chain r c f n).depth < (chain r c f (n+1)).depth :=
  (scheme r (chain r c f n)).gain (f n)

theorem high (f : Real) (n : ℕ) : n ≤ (chain r c f n).depth := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n h => exact Nat.succ_le_of_lt (lt_of_le_of_lt h (grows r c f n))

theorem nested (f : Real) {m n : ℕ} (h : m ≤ n) {a : Real}
    (p : (chain r c f n).Holds a) : (chain r c f m).Holds a := by
  induction h with
  | refl => exact p
  | @step n _ ih => exact ih ((scheme r (chain r c f n)).inside (f n) a p)

def point (f : Real) : Real := fun i => (chain r c f (i+1)).pt i

theorem stays (f : Real) (n : ℕ) : (chain r c f n).Holds (point r c f) := by
  intro i hi
  let m := max n (i+1)
  have anchor : (chain r c f m).Holds (chain r c f m).pt := Same.self _ _
  have l := nested r c f (show i+1 ≤ m from le_max_right _ _) anchor
  have u := nested r c f (show n ≤ m from le_max_left _ _) anchor
  exact (l i (lt_of_lt_of_le i.lt_succ_self (high r c f _))).symm.trans (u i hi)

theorem follows (f : Real) : Path T (point r c f) := by
  intro n
  rw [same_iff.mp (Same.cut (stays r c f n) (high r c f n))]
  exact (chain r c f n).path n

theorem common {f g : Real} {n : ℕ} (e : Same f g n) :
    chain r c f n = chain r c g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain,chain,ih (e.cut n.le_succ),e n n.lt_succ_self]

theorem together {f g : Real} {n : ℕ} (e : Same f g n) :
    Same (point r c f) (point r c g) n := by
  have p := stays r c f n
  have q := stays r c g n
  rw [← common r c e] at q
  exact Same.cut (Same.trans p (Same.symm q)) (high r c f n)

theorem distinct {f g : Real} (n : ℕ) (p : (chain r c f n).Holds (point r c g)) :
    Same f g n := by
  induction n with
  | zero => exact fun i h => False.elim (Nat.not_lt_zero i h)
  | succ n ih =>
    have h := ih (nested r c f n.le_succ p)
    have q := stays r c g (n+1)
    rw [chain,← common r c h] at q
    have last := (scheme r (chain r c f n)).apart (f n) (g n) _ p q
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact h i lt
    · exact last

theorem inverse_near (f : Real) (n : ℕ) :
    ∃ m, ∀ g, Same (point r c g) (point r c f) m → Same g f n :=
  ⟨(chain r c f n).depth,fun g h =>
    (distinct r c (f := f) (g := g) n (Same.trans h (stays r c f n))).symm⟩

end Cut
end
end TreeSep

#print axioms TreeSep.Cut.grows
#print axioms TreeSep.Cut.high
#print axioms TreeSep.Cut.nested
#print axioms TreeSep.Cut.stays
#print axioms TreeSep.Cut.follows
#print axioms TreeSep.Cut.common
#print axioms TreeSep.Cut.together
#print axioms TreeSep.Cut.distinct
#print axioms TreeSep.Cut.inverse_near
