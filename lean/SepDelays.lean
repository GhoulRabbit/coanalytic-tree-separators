import SepBase

/-!
# Disjoint copies with arbitrary finite waiting time

The first move chooses a source and a delay. The next d moves are
dummy symbols. The remaining moves run in the chosen source tree.
-/
namespace TreeSep
namespace Delays

def fork (A : ℕ → Tree) : Tree
  | [] => True
  | i :: u => i.unpair.1 < u.length → A i.unpair.2 (u.drop i.unpair.1)

variable {A : ℕ → Tree}

theorem fork_down (down : ∀ i, Down (A i)) : Down (fork A) := by
  intro x y h
  cases x with
  | nil => trivial
  | cons i x =>
    intro hi
    change i.unpair.1 < (x ++ y).length → A i.unpair.2 ((x ++ y).drop i.unpair.1) at h
    have good := h (by simp; omega)
    rw [List.drop_append_of_le_length hi.le] at good
    exact down _ _ _ good

theorem fork_view {B : ℕ → Tree} {n : ℕ} (v : ∀ i < n, View (A i) (B i) n) :
    View (fork A) (fork B) n := by
  intro s h
  cases s with
  | nil => exact Iff.rfl
  | cons i u =>
    have lt := h.1
    rw [List.length_cons] at lt
    have small : Small (u.drop i.unpair.1) n := by
      refine ⟨by rw [List.length_drop];omega,fun j hj => ?_⟩
      exact h.2 j (List.mem_cons_of_mem i (List.mem_of_mem_drop hj))
    have hi := lt_of_le_of_lt (Nat.unpair_right_le i) (h.2 i (by simp))
    rw [fork,fork,v _ hi _ small]

def skip (d : ℕ) (f : Real) := fun n => f (d+n)

theorem drop_prefix (d n : ℕ) (f : Real) :
    (pre f (d+n)).drop d = pre (skip d f) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,pre_succ,next,List.drop_append_of_le_length (by simp),ih,pre_succ]
    rfl

theorem in_fork {i : ℕ} {f : Real} (p : Path (A i) f) :
    Path (fork A) (cons (Nat.pair 0 i) f) := by
  intro n
  cases n with
  | zero => trivial
  | succ n =>
    rw [pre_cons,fork,Nat.unpair_pair]
    exact fun _ => p n

theorem extract (down : ∀ i, Down (A i)) {g : Real} (h : Path (fork A) g) :
    ∃ i f, Path (A i) f := by
  let d := (g 0).unpair.1
  let i := (g 0).unpair.2
  refine ⟨i,skip d (tail g),fun n => ?_⟩
  have z := h (d+(n+1)+1)
  rw [pre_head,fork,pre_length] at z
  have ok := z (by unfold d; omega)
  rw [drop_prefix,pre_succ,next] at ok
  exact down i _ _ ok

theorem fork_wf (down : ∀ i, Down (A i)) :
    WF (fork A) ↔ ∀ i, WF (A i) := by
  constructor
  · rintro w i ⟨_,p⟩
    exact w ⟨_,in_fork p⟩
  rintro w ⟨_,p⟩
  obtain ⟨i,f,h⟩ := extract down p
  exact w i ⟨f,h⟩

def start (i j : ℕ) : Node := Nat.pair i j :: List.replicate i 0

theorem wait_ok (A : ℕ → Tree) (i j d : ℕ) (le : d ≤ i) :
    fork A (Nat.pair i j :: List.replicate d 0) := by
  simp [fork,not_lt.mpr le]

theorem copy (i j : ℕ) (u : Node) (k : ℕ) (h : A j (next u k)) :
    fork A (next (start i j ++ u) k) := by
  simp only [next,start,List.cons_append,List.append_assoc,fork,Nat.unpair_pair]
  rw [List.drop_append_of_le_length (by simp),List.drop_eq_nil_of_le (by simp)]
  exact fun _ => h

end Delays
end TreeSep

#print axioms TreeSep.Delays.fork_down
#print axioms TreeSep.Delays.fork_view
#print axioms TreeSep.Delays.drop_prefix
#print axioms TreeSep.Delays.in_fork
#print axioms TreeSep.Delays.extract
#print axioms TreeSep.Delays.fork_wf
#print axioms TreeSep.Delays.wait_ok
#print axioms TreeSep.Delays.copy
