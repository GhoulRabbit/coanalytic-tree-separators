import SepArray
import SepClassical

/-!
# One embedding for countably many presentations and tests

The delayed sum codes intersection on the source side and the
product codes union on the test side. A union of valid tests is valid.
On a well-founded output all tests must accept. At any other output
all tests must reject.
-/
namespace TreeSep
noncomputable section

def many (D : ℕ → Data) : Data where
  A := fun z => Delays.fork (fun j => (D j).A z)
  B := fun z T => Lanes.product (fun i => (D i).B z T)
  left := fun z => Delays.fork_down (fun j => (D j).left z)
  right := fun z T => Lanes.product_down (fun i => (D i).right z T)
  first := by
    intro z n
    choose l h using fun j => (D j).first z n
    refine ⟨(Finset.range n).sup l, fun w e => Delays.fork_view (fun j hj => ?_)⟩
    exact h j w (e.cut (Finset.le_sup (Finset.mem_range.mpr hj)))
  second := by
    intro z T n
    choose l h using fun i => (D i).second z T n
    refine ⟨(Finset.range n).sup l, fun w U e v => Lanes.product_view (fun i hi => ?_)⟩
    have le : l i ≤ (Finset.range n).sup l := Finset.le_sup (Finset.mem_range.mpr hi)
    exact h i w U (e.cut le) (v.cut le)

variable {D : ℕ → Data} {z : Real}

theorem many_source (D : ℕ → Data) (z : Real) :
    WF ((many D).A z) ↔ ∀ j, WF ((D j).A z) :=
  Delays.fork_wf (fun j => (D j).left z)

theorem many_tests (D : ℕ → Data) (z : Real) (T : Tree) :
    WF ((many D).B z T) ↔ ∃ i, WF ((D i).B z T) :=
  Lanes.product_wf (fun i => (D i).right z T)

theorem many_valid (h : ∀ i, (D i).Valid z) : (many D).Valid z := by
  intro T t
  constructor
  · exact fun wf => (many_tests D z T).mpr ⟨0,(h 0 T t).1 wf⟩
  · intro ub wf
    obtain ⟨i,e⟩ := (many_tests D z T).mp wf
    exact (h i T t).2 ub e

theorem many_iff (h : ∀ i, (D i).Valid z) :
    (∀ j, WF ((D j).A z)) ↔ WF ((many D).result z) :=
  (many_source D z).symm.trans ((many D).diagonal (many_valid h))

theorem many_agree (h : ∀ i, (D i).Valid z) (i : ℕ) :
    WF ((many D).result z) ↔ WF ((D i).B z ((many D).result z)) :=
  ⟨(h i _ ((many D).output z)).1,fun b =>
    ((many D).accepted (many_valid h)).mp ((many_tests D z _).mpr ⟨i,b⟩)⟩

theorem many_strict (h : WF ((many D).result z)) (j i : ℕ) :
    Strict ((D j).A z) ((D i).B z ((many D).result z)) :=
  Strict.each (A := fun j => (D j).A z) (B := fun i => (D i).B z ((many D).result z))
    ((many D).rank_gain h) j i

theorem simultaneous (D : ℕ → Data) :
    ∃ F, Embeds F ∧ ∀ z, (∀ i, (D i).Valid z) →
      ((∀ j, WF ((D j).A z)) ↔ WF (F z)) ∧
      (∀ i, WF (F z) ↔ WF ((D i).B z (F z))) ∧
      (WF (F z) → ∀ j i, Strict ((D j).A z) ((D i).B z (F z))) ∧
      Rich (Path (F z)) :=
  ⟨_,(many D).embeds,fun _ h => ⟨many_iff h,many_agree h,fun e => many_strict e,
    (many D).rich (many_valid h)⟩⟩

end
end TreeSep

#print axioms TreeSep.many_source
#print axioms TreeSep.many_tests
#print axioms TreeSep.many_valid
#print axioms TreeSep.many_iff
#print axioms TreeSep.many_agree
#print axioms TreeSep.many_strict
#print axioms TreeSep.simultaneous
