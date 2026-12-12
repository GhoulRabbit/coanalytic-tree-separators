import SepBaire

/-!
# Parametrizations of branch spaces and closed products

We express a homeomorphism by a common parameter space with continuous,
bijective coordinate maps and continuous inverses. The functions only
matter on the indicated domains. Prefixes form the neighbourhood basis.
-/
namespace TreeSep
noncomputable section

structure Chart (P Q : Real → Prop) (F : Real → Real) : Prop where
  maps : ∀ f, P f → Q (F f)
  onto : ∀ g, Q g → ∃ f, P f ∧ F f = g
  inj : ∀ f g, P f → P g → F f = F g → f = g
  near : ∀ f, P f → ∀ n, ∃ m, ∀ g, P g → Same g f m → Same (F g) (F f) n
  back : ∀ f, P f → ∀ n, ∃ m, ∀ g, P g → Same (F g) (F f) m → Same g f n

def SameSpace (K T : Tree) :=
  ∃ (P : Real → Prop) (F G : Real → Real), Chart P (Path K) F ∧ Chart P (Path T) G

theorem Chart.id (P : Real → Prop) : Chart P P (fun x => x) :=
  ⟨fun _ h => h,fun f h => ⟨f,h,rfl⟩,fun _ _ _ _ h => h,
    fun _ _ n => ⟨n,fun _ _ e => e⟩,fun _ _ n => ⟨n,fun _ _ e => e⟩⟩

theorem BaireCopy.chart {T : Tree} (e : BaireCopy T) :
    ∃ F, Chart (fun _ => True) (Path T) F := by
  obtain ⟨F,inj,a,b,c⟩ := e
  refine ⟨F,fun g _ => (a _).mpr ⟨g,rfl⟩,?_,fun _ _ _ _ h => inj h,
    fun f _ n => ⟨n,fun g _ e => b g f n e⟩,?_⟩
  · intro g p
    obtain ⟨f,h⟩ := (a g).mp p
    exact ⟨f,trivial,h⟩
  · intro f _ n
    obtain ⟨m,h⟩ := c f n
    exact ⟨m,fun g _ => h g⟩

theorem BaireCopy.same {K T : Tree} (a : BaireCopy K) (b : BaireCopy T) :
    SameSpace K T := by
  obtain ⟨F,h⟩ := a.chart
  obtain ⟨G,k⟩ := b.chart
  exact ⟨_,F,G,h,k⟩

theorem WF.same {K T : Tree} (a : WF K) (b : WF T) : SameSpace K T :=
  ⟨Path K,_,fun f => f,Chart.id _,fun f p => (a ⟨f,p⟩).elim,fun g p => (b ⟨g,p⟩).elim,
    fun _ _ _ _ e => e,fun _ _ n => ⟨n,fun _ _ e => e⟩,fun _ _ n => ⟨n,fun _ _ e => e⟩⟩

def zip (f g : Real) : Real := fun i => Nat.pair (f i) (g i)
def fst (h : Real) : Real := fun i => (h i).unpair.1
def snd (h : Real) : Real := fun i => (h i).unpair.2

@[simp] theorem fst_zip (f g : Real) : fst (zip f g) = f := by
  funext i
  simp [fst,zip]

@[simp] theorem snd_zip (f g : Real) : snd (zip f g) = g := by
  funext i
  simp [snd,zip]

@[simp] theorem zip_parts (h : Real) : zip (fst h) (snd h) = h := by
  funext i
  simp [fst,snd,zip]

theorem Same.zip {f g x y : Real} {n : ℕ} (e : Same f g n) (b : Same x y n) :
    Same (TreeSep.zip f x) (TreeSep.zip g y) n := by
  intro i h
  simp [TreeSep.zip,e i h,b i h]

theorem Same.fst {f g : Real} {n : ℕ} (e : Same f g n) :
    Same (TreeSep.fst f) (TreeSep.fst g) n :=
  fun i h => congrArg (fun x : ℕ => x.unpair.1) (e i h)

theorem Same.snd {f g : Real} {n : ℕ} (e : Same f g n) :
    Same (TreeSep.snd f) (TreeSep.snd g) n :=
  fun i h => congrArg (fun x : ℕ => x.unpair.2) (e i h)

def times (P Q : Fibre) : Fibre := fun z T h => P z T (fst h) ∧ Q z T (snd h)

theorem Closed.times {P Q : Fibre} (p : Closed P) (q : Closed Q) :
    Closed (TreeSep.times P Q) := by
  intro z T f obs
  constructor
  · apply p
    intro n
    obtain ⟨w,U,g,h,v,e,k⟩ := obs n
    exact ⟨w,U,_,h,v,e.fst,k.1⟩
  · apply q
    intro n
    obtain ⟨w,U,g,h,v,e,k⟩ := obs n
    exact ⟨w,U,_,h,v,e.snd,k.2⟩

theorem closed_paths (K : Tree) : Closed (fun _ _ => Path K) := by
  intro _ _ f h n
  obtain ⟨_,_,g,_,_,e,k⟩ := h n
  rw [← same_iff.mp e]
  exact k n

end
end TreeSep

#print axioms TreeSep.Chart.id
#print axioms TreeSep.BaireCopy.chart
#print axioms TreeSep.BaireCopy.same
#print axioms TreeSep.WF.same
#print axioms TreeSep.fst_zip
#print axioms TreeSep.snd_zip
#print axioms TreeSep.zip_parts
#print axioms TreeSep.Same.zip
#print axioms TreeSep.Same.fst
#print axioms TreeSep.Same.snd
#print axioms TreeSep.Closed.times
#print axioms TreeSep.closed_paths
