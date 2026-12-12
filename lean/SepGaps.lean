import SepArray
import SepOrdinal

/-!
# Unbounded finite gaps in each pair of ranks

The choice of delay is independent of the test number. For lane i and
an arbitrary n, choose delay i+n. The resulting comparison puts the
source below a node of depth n+1 in the individual witness tree.
-/
namespace TreeSep
noncomputable section

def steps (z : Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => z
  | n+1 => Order.succ (steps z n)

theorem climb {B : Tree} (b : Down B) (wb : WF B) (x u : Node) (h : B (x ++ u))
    (z : Ordinal.{0}) (le : z ≤ height b wb (x ++ u)) :
    steps z u.length ≤ height b wb x := by
  induction u generalizing x with
  | nil => simpa [steps] using le
  | cons a u ih =>
    have pass : B (next x a ++ u) := by simpa [next] using h
    have e : z ≤ height b wb (next x a ++ u) := by simpa [next] using le
    rw [List.length_cons,steps,Order.succ_le_iff]
    exact lt_of_le_of_lt (ih _ pass e) (lower b wb x a (b _ _ pass))

theorem Strict.depth {A B : ℕ → Tree}
    (h : Strict (Delays.fork A) (Lanes.product B)) (j i n : ℕ)
    (a : Down (A j)) (wa : WF (A j)) (b : Down (B i)) (wb : WF (B i)) :
    ∃ v : Node, v.length = n+1 ∧ B i v ∧ height a wa [] ≤ height b wb v := by
  obtain ⟨_,_,R,sim,init⟩ := h
  obtain ⟨u,len,pu,hu⟩ := wait_steps sim init (i+n) j (i+n) le_rfl
  refine ⟨Lanes.project i u,by rw [Lanes.size,len]; omega, pu i (by omega),?_⟩
  apply (lane_sim sim i j (i+n)).ord a wa b wb
  exact ⟨u,by omega,rfl,by simpa [Delays.start] using hu⟩

theorem Strict.gaps {A B : ℕ → Tree}
    (h : Strict (Delays.fork A) (Lanes.product B)) (j i n : ℕ)
    (a : Down (A j)) (wa : WF (A j)) (b : Down (B i)) (wb : WF (B i)) :
    steps (height a wa []) n < height b wb [] := by
  obtain ⟨v,len,pv,le⟩ := h.depth j i n a wa b wb
  have e := climb b wb [] v (by simpa using pv) (height a wa []) (by simpa using le)
  rwa [len,steps,Order.succ_le_iff] at e

theorem Strict.limit {A B : ℕ → Tree}
    (h : Strict (Delays.fork A) (Lanes.product B)) (j i : ℕ)
    (a : Down (A j)) (wa : WF (A j)) (b : Down (B i)) (wb : WF (B i)) :
    (⨆ n : ℕ, steps (height a wa []) n) ≤ height b wb [] :=
  Ordinal.iSup_le (fun n => (h.gaps j i n a wa b wb).le)

end
end TreeSep

#print axioms TreeSep.climb
#print axioms TreeSep.Strict.depth
#print axioms TreeSep.Strict.gaps
#print axioms TreeSep.Strict.limit
