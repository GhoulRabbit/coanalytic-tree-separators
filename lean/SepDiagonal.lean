import SepFeedback
import SepLimit
import SepRich

/-!
# Diagonalization and strict comparison of witness trees

The second tree can inspect the tentative output. When its well-founded
class includes all well-founded outputs and excludes all unique-branch
outputs, the feedback equation forces the desired equivalences.
-/
namespace TreeSep
noncomputable section

structure Data where
  A : Real → Tree
  B : Real → Tree → Tree
  left : ∀ z, Down (A z)
  right : ∀ z T, Down (B z T)
  first : ∀ z n, ∃ l, ∀ w, Same w z l → View (A w) (A z) n
  second : ∀ z T n, ∃ l, ∀ w U, Same w z l → View U T l → View (B w U) (B z T) n

namespace Data
variable (D : Data)

def Valid (z : Real) :=
  ∀ T, Down T → (WF T → WF (D.B z T)) ∧ (UB T → ¬WF (D.B z T))

def check : Fibre := fun z T f => Cert (D.A z) (D.B z T) f

theorem closed : Closed D.check := by
  intro z T f approx
  apply close_cert
  intro n
  obtain ⟨b,hb⟩ := D.first z n
  obtain ⟨c,hc⟩ := D.second z T n
  obtain ⟨w,U,g,e,v,h,p⟩ := approx (max n (max b c))
  exact ⟨D.A w,D.B w U,g,hb w (e.cut (by omega)),
    hc w U (e.cut (by omega)) (v.cut (by omega)),h.cut (by omega),p⟩

def result (z : Real) := feedback D.check z
def opponent (z : Real) := D.B z (D.result z)

theorem output (z : Real) : Down (D.result z) := feedback_down _ _
theorem to_path (z : Real) (f : Real) :
    Path (D.result z) (cons 0 f) ↔ Cert (D.A z) (D.opponent z) f :=
  encode_path D.closed f

theorem from_output {z : Real} {a : Real} (h : Path (D.result z) a) :
    a = cons 0 (tail a) ∧ Cert (D.A z) (D.opponent z) (tail a) :=
  decode_path D.closed h

theorem at_most_one {z : Real} (wf : WF (D.opponent z)) {a b : Real}
    (ha : Path (D.result z) a) (hb : Path (D.result z) b) : a = b := by
  obtain ⟨ea,h⟩ := D.from_output ha
  obtain ⟨eb,k⟩ := D.from_output hb
  have e := Cert.unique (D.left z) (D.right z _) wf h k
  exact ea.trans ((congrArg (cons 0) e).trans eb.symm)

theorem accepted {z : Real} (valid : D.Valid z) :
    WF (D.opponent z) ↔ WF (D.result z) := by
  obtain ⟨yes,no⟩ := valid _ (D.output z)
  refine ⟨fun wf => ?_,yes⟩
  rintro ⟨a,h⟩
  exact no ⟨a,h,fun b hb => D.at_most_one wf hb h⟩ wf

theorem source_of_path (z : Real) {a : Real} (h : Path (D.A z) a) :
    ∃ b, Path (D.result z) b :=
  ⟨_,(D.to_path z _).mpr (from_path h (D.opponent z))⟩

theorem transferred {z : Real} (valid : D.Valid z) {b : Real} (h : Path (D.result z) b) :
    (∃ a, Path (D.A z) a) ∧ ∃ c, Path (D.opponent z) c := by
  have live : ∃ c, Path (D.opponent z) c :=
    Classical.byContradiction fun none => (D.accepted valid).mp none ⟨b,h⟩
  obtain ⟨c,k⟩ := live
  exact ⟨(D.from_output h).2.pull (D.left z) k,c,k⟩

theorem diagonal {z : Real} (valid : D.Valid z) :
    WF (D.A z) ↔ WF (D.result z) :=
  ⟨fun wf ⟨_,h⟩ => wf (D.transferred valid h).1,
    fun wf ⟨_,h⟩ => wf (D.source_of_path z h)⟩

theorem rank_gain {z : Real} (h : WF (D.result z)) :
    Strict (D.A z) (D.opponent z) :=
  absent fun ⟨_,c⟩ => h ⟨_,(D.to_path z _).mpr c⟩

theorem rich {z : Real} (valid : D.Valid z) : Rich (Path (D.result z)) := by
  intro f h n
  obtain ⟨c,k⟩ := (D.transferred valid h).2
  obtain ⟨e,p⟩ := D.from_output h
  obtain ⟨a,ha⟩ := branch_rich _ k _ p n
  refine ⟨a+1,fun u => ?_⟩
  obtain ⟨g,q,s,t⟩ := ha u
  refine ⟨cons 0 g,(D.to_path z g).mpr q,?_,t⟩
  have same : Same (cons 0 g) (cons 0 (tail f)) (n+1) := by
    rw [same_iff,pre_cons,pre_cons,same_iff.mp s]
  rw [← e] at same
  exact same.cut (Nat.le_succ _)

theorem separator (z : Real) (valid : D.Valid z) :
    (WF (D.A z) ↔ WF (D.result z)) ∧
    (WF (D.result z) ↔ WF (D.opponent z)) ∧
    (WF (D.A z) → Strict (D.A z) (D.opponent z)) ∧ Rich (Path (D.result z)) :=
  ⟨D.diagonal valid,(D.accepted valid).symm,fun h =>
    D.rank_gain ((D.diagonal valid).mp h),D.rich valid⟩

end Data
end
end TreeSep

#print axioms TreeSep.Data.closed
#print axioms TreeSep.Data.output
#print axioms TreeSep.Data.to_path
#print axioms TreeSep.Data.from_output
#print axioms TreeSep.Data.at_most_one
#print axioms TreeSep.Data.accepted
#print axioms TreeSep.Data.source_of_path
#print axioms TreeSep.Data.transferred
#print axioms TreeSep.Data.diagonal
#print axioms TreeSep.Data.rank_gain
#print axioms TreeSep.Data.rich
#print axioms TreeSep.Data.separator
