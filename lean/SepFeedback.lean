import SepLayer

/-!
# A tree that reads its own finite observations

After n iterations the n-box is stationary. Its stationary value is used
to define the limit tree. There is no effectiveness hypothesis on the
closed set, and no fixed point theorem from recursion theory is used.
-/
namespace TreeSep
noncomputable section

def iterate (P : Fibre) (z : Real) : ℕ → Tree
  | 0 => fun _ => False
  | n+1 => Layer P z (iterate P z n)

theorem stationary (P : Fibre) (z : Real) (k : ℕ) :
    ∀ n m, k ≤ n → k ≤ m → View (iterate P z n) (iterate P z m) k := by
  induction k with
  | zero => exact fun _ _ _ _ _ h => (Nat.not_lt_zero _ h.1).elim
  | succ k ih =>
    rintro (_|n) (_|m) hn hm <;> try omega
    exact Layer.delay P (Same.self z k) (ih n m (by omega) (by omega))

def feedback (P : Fibre) (z : Real) : Tree :=
  fun s => iterate P z (small_at s).choose s

theorem holds (P : Fibre) (z : Real) (n : ℕ) :
    View (feedback P z) (iterate P z n) n := by
  intro s hs
  let k := (small_at s).choose
  rcases le_total k n with e | e
  · exact stationary P z k k n le_rfl e s (small_at s).choose_spec
  exact stationary P z n k n e le_rfl s hs

theorem identical {T U : Tree} (v : ∀ n, View T U n) : T = U := by
  funext s
  obtain ⟨n,hn⟩ := small_at s
  exact propext (v n s hn)

theorem unfolds (P : Fibre) (z : Real) :
    feedback P z = Layer P z (feedback P z) := by
  apply identical
  intro n
  have step := Layer.delay P (Same.self z n) (holds P z n)
  exact ((holds P z (n+1)).trans step.symm).cut (Nat.le_succ n)

theorem unique (P : Fibre) (z : Real) {T : Tree} (fixed : T = Layer P z T) :
    T = feedback P z := by
  apply identical
  intro n
  induction n with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h.1).elim
  | succ n ih =>
    have h := Layer.delay P (Same.self z n) ih
    rw [← fixed,← unfolds] at h
    exact h

theorem continuous (P : Fibre) {z w : Real} {n : ℕ} (h : Same z w n) :
    View (feedback P z) (feedback P w) (n+1) := by
  induction n with
  | zero =>
    rw [unfolds P z,unfolds P w]
    exact Layer.delay P h (fun _ a => (Nat.not_lt_zero _ a.1).elim)
  | succ n ih =>
    rw [unfolds P z,unfolds P w]
    exact Layer.delay P h (ih (h.cut (Nat.le_succ n)))

theorem feedback_down (P : Fibre) (z : Real) : Down (feedback P z) := by
  rw [unfolds]
  exact Layer.down _ _ _

theorem marker (P : Fibre) (z : Real) (i j : ℕ) :
    feedback P z [i+1,j] ↔ j = z i := by
  rw [unfolds]
  simp [Layer]

theorem recover (P : Fibre) (z : Real) (n : ℕ) :
    ∃ b, ∀ w, View (feedback P w) (feedback P z) b → Same w z n := by
  choose t ht using fun i => small_at [i+1,z i]
  refine ⟨(Finset.range n).sup t,fun w v i hi => ?_⟩
  have le := Finset.le_sup (f:=t) (Finset.mem_range.mpr hi)
  have h := v _ ((ht i).up le)
  rw [marker,marker] at h
  exact (h.mpr rfl).symm

theorem embedding (P : Fibre) : Function.Injective (feedback P) := by
  intro w z e
  funext i
  have h := (marker P z i (z i)).mpr rfl
  rw [← e] at h
  exact ((marker P w _ _).mp h).symm

variable {P : Fibre} {z f : Real}

theorem encode_path (closed : Closed P) (f : Real) :
    Path (feedback P z) (cons 0 f) ↔ P z (feedback P z) f := by
  have eq := Layer.path closed z (feedback P z) f
  rw [← unfolds] at eq
  exact eq

theorem decode_path (closed : Closed P) (h : Path (feedback P z) f) :
    f = cons 0 (tail f) ∧ P z (feedback P z) (tail f) := by
  rw [unfolds] at h
  exact Layer.decode closed h

end
end TreeSep

#print axioms TreeSep.stationary
#print axioms TreeSep.holds
#print axioms TreeSep.identical
#print axioms TreeSep.unfolds
#print axioms TreeSep.unique
#print axioms TreeSep.continuous
#print axioms TreeSep.feedback_down
#print axioms TreeSep.marker
#print axioms TreeSep.recover
#print axioms TreeSep.embedding
#print axioms TreeSep.encode_path
#print axioms TreeSep.decode_path
