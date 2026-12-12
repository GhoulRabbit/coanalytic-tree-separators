import SepRich

/-!
# Countable clopen partitions in rich branch spaces

A cut is a realized cylinder. Extend to a level exposing a coordinate
unbounded on the cylinder. The distinct extensions form a countably
infinite partition. Their enumerations need no effective choices.
-/
namespace TreeSep
noncomputable section

structure Cut (T : Tree) where
  pt : Real
  path : Path T pt
  depth : ℕ

namespace Cut
variable {T : Tree}

def Holds (c : Cut T) (f : Real) := Same f c.pt c.depth
def Piece (c : Cut T) (m : ℕ) :=
  {u : Node // ∃ f, Path T f ∧ c.Holds f ∧ pre f m = u}

theorem infinite_pieces (c : Cut T) (rich : Rich (Path T)) :
    ∃ m, c.depth < m ∧ Infinite (Piece c m) := by
  obtain ⟨k,v⟩ := rich c.pt c.path c.depth
  let m := max (c.depth+1) (k+1)
  refine ⟨m,by unfold m; omega,⟨fun fin => ?_⟩⟩
  letI : Finite (Piece c m) := fin
  obtain ⟨l,_,all⟩ := Finite.exists_univ_list (Piece c m)
  let val : Piece c m → ℕ := fun p => p.val.getD k 0
  have bd (xs : List (Piece c m)) : ∃ n, ∀ p ∈ xs, val p ≤ n := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons p xs ih =>
      obtain ⟨n,h⟩ := ih
      refine ⟨max n (val p),fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | mem
      · exact le_max_right _ _
      · exact le_trans (h _ mem) (le_max_left _ _)
  obtain ⟨n,small⟩ := bd l
  obtain ⟨g,p,s,big⟩ := v n
  let u : Piece c m := ⟨pre g m,g,p,s,rfl⟩
  have e : (pre g m).getD k 0 ≤ n := small u (all u)
  rw [read_pre g (by unfold m; omega)] at e
  omega

structure Split (c : Cut T) where
  child : ℕ → Cut T
  gain : ∀ i, c.depth < (child i).depth
  inside : ∀ i f, (child i).Holds f → c.Holds f
  apart : ∀ i j f, (child i).Holds f → (child j).Holds f → i = j
  cover : ∀ f, Path T f → c.Holds f → ∃ i, (child i).Holds f

theorem splitting (c : Cut T) (rich : Rich (Path T)) : Nonempty (Split c) := by
  classical
  obtain ⟨m,gain,inf⟩ := infinite_pieces c rich
  letI : Infinite (Piece c m) := inf
  letI : Encodable (Piece c m) := Encodable.ofInj Subtype.val Subtype.val_injective
  letI : Denumerable (Piece c m) := Denumerable.ofEncodableOfInfinite _
  let e : ℕ ≃ Piece c m := (Denumerable.eqv _).symm
  choose g prop using fun i => (e i).property
  let k : ℕ → Cut T := fun i => ⟨g i,(prop i).1,m⟩
  have iff (i : ℕ) (f : Real) : (k i).Holds f ↔ pre f m = (e i).val := by
    change Same f (g i) m ↔ _
    rw [same_iff,(prop i).2.2]
  refine ⟨⟨k,fun _ => gain,?_,?_,?_⟩⟩
  · intro i f h
    exact Same.trans (Same.cut h gain.le) (prop i).2.1
  · intro i j f h v
    exact e.injective (Subtype.ext (((iff i f).mp h).symm.trans ((iff j f).mp v)))
  · intro f p s
    let u : Piece c m := ⟨pre f m,f,p,s,rfl⟩
    obtain ⟨i,hi⟩ := e.surjective u
    exact ⟨i,(iff i f).mpr (by rw [hi])⟩

def scheme (r : Rich (Path T)) (c : Cut T) : Split c := Classical.choice (splitting c r)

end Cut
end
end TreeSep

#print axioms TreeSep.Cut.infinite_pieces
#print axioms TreeSep.Cut.splitting
