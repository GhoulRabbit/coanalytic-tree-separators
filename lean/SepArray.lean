import SepCompare
import SepLanes
import SepDelays

/-!
# Pulling a strict comparison back to every pair of lanes

A simulation starts with one extra move in the product. Follow the
copy of source j with delay i. Exactly one move has then been made
in lane i. All subsequent moves project to individual moves.
-/
namespace TreeSep

private theorem replicate_last (n : ℕ) :
    List.replicate (n+1) (0 : ℕ) = List.replicate n 0 ++ [0] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, List.cons_append]
    exact congrArg (List.cons 0) ih

variable {A B : ℕ → Tree} {R : Rel}

theorem wait_steps (sim : Sim (Lanes.product B) (Delays.fork A) R)
    {k : ℕ} (init : R (next [] k) []) (i j d : ℕ) (le : d ≤ i) :
    ∃ y : Node, y.length = d+2 ∧ Lanes.product B y ∧
      R y (Nat.pair i j :: List.replicate d 0) := by
  induction d with
  | zero =>
    obtain ⟨a,p,h⟩ := sim _ _ init (Nat.pair i j) (Delays.wait_ok A i j 0 le)
    exact ⟨_, rfl, p, h⟩
  | succ d ih =>
    obtain ⟨y,len,_,h⟩ := ih (by omega)
    have step : Delays.fork A (next (Nat.pair i j :: List.replicate d 0) 0) := by
      simpa only [replicate_last, next, List.cons_append] using Delays.wait_ok A i j (d+1) le
    obtain ⟨a,p,h'⟩ := sim _ _ h 0 step
    refine ⟨next y a, by simp [next,len], p, ?_⟩
    simpa only [replicate_last, next, List.cons_append] using h'

def laneRel (R : Rel) (i j d : ℕ) : Rel := fun v x =>
  ∃ u : Node, i+1 ≤ u.length ∧ Lanes.project i u = v ∧ R u (Delays.start d j ++ x)

theorem lane_sim (sim : Sim (Lanes.product B) (Delays.fork A) R) (i j d : ℕ) :
    Sim (B i) (A j) (laneRel R i j d) := by
  rintro _ x ⟨u,le,rfl,h⟩ b e
  obtain ⟨a,pa,h'⟩ := sim _ _ h b (Delays.copy d j x b e)
  have pv := pa i (by simp [next]; omega)
  rw [Lanes.project_next _ _ _ le] at pv
  refine ⟨Lanes.digit i a,pv,next u a,by simp [next]; omega,Lanes.project_next _ _ _ le,?_⟩
  simpa [next, List.append_assoc] using h'

theorem Strict.each (h : Strict (Delays.fork A) (Lanes.product B)) (j i : ℕ) :
    Strict (A j) (B i) := by
  obtain ⟨_,_,R,sim,init⟩ := h
  obtain ⟨u,len,pu,hu⟩ := wait_steps sim init i j i le_rfl
  have eq : (Lanes.project i u).length = 1 := by rw [Lanes.size,len]; omega
  obtain ⟨a,ha⟩ : ∃ a, Lanes.project i u = next [] a := by
    cases e : Lanes.project i u with
    | nil => simp [e] at eq
    | cons a l =>
      have l0 : l = [] := by simpa [e] using eq
      exact ⟨a, by rw [l0]; rfl⟩
  refine ⟨a,ha ▸ pu i (by omega),laneRel R i j i,lane_sim sim i j i,u,by omega,ha,?_⟩
  simpa [Delays.start] using hu

end TreeSep

#print axioms TreeSep.wait_steps
#print axioms TreeSep.lane_sim
#print axioms TreeSep.Strict.each
