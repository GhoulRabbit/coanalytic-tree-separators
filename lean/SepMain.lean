import SepGaps
import SepIdentity

/-!
# Simultaneous domination by the output and every test tree

The test gates and the source presentations are indexed independently.
At every valid parameter the same embedding serves all of them. Each
accepting tree dominates each source by at least omega additional levels.
-/
namespace TreeSep
noncomputable section

def Boost (A B : Tree) :=
  ∀ (a : Down A) (wa : WF A) (b : Down B) (wb : WF B),
    (⨆ n : ℕ, steps (height a wa []) n) ≤ height b wb []

theorem boost_many {D : ℕ → Data} {z : Real} (wf : WF ((many D).result z)) (j i : ℕ) :
    Boost ((D j).A z) ((D i).B z ((many D).result z)) :=
  Strict.limit (A := fun j => (D j).A z) (B := fun i => (D i).B z ((many D).result z))
    ((many D).rank_gain wf) j i

theorem rank_amplification (D : ℕ → Data) :
    ∃ F, Embeds F ∧ ∀ z, (∀ i, (D i).Valid z) →
      ((∀ j, WF ((D j).A z)) ↔ WF (F z)) ∧
      (∀ i, WF (F z) ↔ WF ((D i).B z (F z))) ∧
      (WF (F z) → ∀ j, Boost ((D j).A z) (F z) ∧
        ∀ i, Boost ((D j).A z) ((D i).B z (F z))) ∧
      Rich (Path (F z)) := by
  let H := many (includeSelf D)
  refine ⟨H.result,H.embeds,fun z h => ?_⟩
  have v := include_valid h
  refine ⟨include_source.trans (many_iff v),fun i => many_agree v (i+1),?_,
    H.rich (many_valid v)⟩
  intro wf j
  refine ⟨?_,fun i => boost_many (D := includeSelf D) wf (j+1) (i+1)⟩
  have e : Boost ((D j).A z) (core (H.result z)) :=
    boost_many (D := includeSelf D) wf (j+1) 0
  rwa [core_eq (H.output z)] at e

end
end TreeSep

#print axioms TreeSep.boost_many
#print axioms TreeSep.rank_amplification
