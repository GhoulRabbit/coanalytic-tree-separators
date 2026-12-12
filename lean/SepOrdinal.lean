import SepCompare
import Mathlib.SetTheory.Ordinal.Rank

/-!
# Classical ordinal ranks

We take the height at the empty position, even for a tree that omits
the empty sequence. Its children, rather than its membership, determine
the rank. The two conventions agree at every nonempty tree.
-/
namespace TreeSep
noncomputable section

def Child (A : Tree) (y x : Node) := ∃ i, A (next x i) ∧ y = next x i

variable {A B : Tree}

theorem accessible (a : Down A) (wf : WF A) : ∀ x, Acc (Child A) x := by
  apply wf.induct a (Acc (Child A))
  intro x ih
  refine Acc.intro x ?_
  rintro _ ⟨i,h,rfl⟩
  exact ih i h

def height (a : Down A) (wf : WF A) (x : Node) : Ordinal.{0} :=
  (accessible a wf x).rank

theorem lower (a : Down A) (wf : WF A) (x : Node) (i : ℕ) (child : A (next x i)) :
    height a wf (next x i) < height a wf x :=
  (accessible a wf x).rank_lt_of_rel (a := next x i) ⟨i,child,rfl⟩

theorem upper (a : Down A) (wf : WF A) (x : Node) {z : Ordinal.{0}}
    (h : ∀ i, A (next x i) → height a wf (next x i) < z) : height a wf x ≤ z := by
  unfold height
  rw [Acc.rank_eq]
  apply Ordinal.iSup_le
  rintro ⟨_,i,t,rfl⟩
  exact Order.succ_le_iff.mpr (h i t)

theorem more (a : Down A) (wf : WF A) (x : Node) {z : Ordinal.{0}}
    (h : z < height a wf x) : ∃ i, A (next x i) ∧ z ≤ height a wf (next x i) := by
  by_contra! bad
  exact (not_le_of_gt h) (upper a wf x bad)

theorem Sim.ord {R : Rel} (s : Sim B A R) (a : Down A) (wa : WF A)
    (b : Down B) (wb : WF B) : ∀ x y, R y x → height a wa x ≤ height b wb y := by
  apply wa.induct a (fun x => ∀ y, R y x → height a wa x ≤ height b wb y)
  intro x ih y h
  apply upper
  intro i child
  obtain ⟨j,matchB,r⟩ := s y x h i child
  exact lt_of_le_of_lt (ih i child _ r) (lower b wb y j matchB)

theorem sim_heights (a : Down A) (wa : WF A) (b : Down B) (wb : WF B) :
    Sim B A (fun y x => height a wa x ≤ height b wb y) := by
  intro y x le i h
  exact more b wb y (lt_of_lt_of_le (lower a wa x i h) le)

theorem strict_iff (a : Down A) (wa : WF A) (b : Down B) (wb : WF B) :
    Strict A B ↔ height a wa [] < height b wb [] := by
  constructor
  · rintro ⟨j,t,_,s,h⟩
    exact lt_of_le_of_lt (s.ord a wa b wb _ _ h) (lower b wb [] j t)
  · intro h
    obtain ⟨j,t,le⟩ := more b wb [] h
    exact ⟨j,t,_,sim_heights a wa b wb,le⟩

end
end TreeSep

#print axioms TreeSep.accessible
#print axioms TreeSep.lower
#print axioms TreeSep.upper
#print axioms TreeSep.more
#print axioms TreeSep.Sim.ord
#print axioms TreeSep.sim_heights
#print axioms TreeSep.strict_iff
