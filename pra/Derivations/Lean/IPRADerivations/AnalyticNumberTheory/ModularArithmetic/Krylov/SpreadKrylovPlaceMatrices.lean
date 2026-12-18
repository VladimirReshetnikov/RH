import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovPlaceCount

/-! Supply the one-place count with matrix data. The reference
for the probe rows is indexed by the first vector, and the
reference for relative matrices by both endpoints. Compute the
required moments and their vanishing from the recurrences. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atVector (U X Y : PTm 3) (v b h d A : PTm 2) (p N L z s i : PTm n) :=
  columns X v p N L z ⋏ reverseRows X A p N L z ⋏
  basisData U X Y v b h d p N L z s ⋏ lastDual A U N L (pairT L z) s ⋏ units d p L s ⋏
  basisData U X Y v b h d p N L z (pairT i z) ⋏ sameProduct d p L (pairT i z) s

ipra_subst atVector [subst_units]

theorem from_matrix (U X Y : PTm 3) (v b h d A : PTm 2) (p N L q s i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt L N)
    (m : Γ ⊢[PRAAx] atVector U X Y v b h d A p N L (args p N L q) s i) :
    let z := args p N L q
    Γ ⊢[PRAAx] probeData X A v (sample A v) p N L z ⋏ observed (rows U) v (sample A v) p N L z i := by
  intro z
  unfold atVector at m
  ipra_rcases m as ⟨a,r,k,w,u,c,e⟩
  have init := reference_tests U X Y A v b h d p N L q s hp hn a k w u
  have obs := same_samples U X Y A v b h d p N L q s i hp hn a k w c e
  exact .andI (.andI init.andE₁ (.andI init.andE₂ (.andI r (.andI a (sample_moments A v p N L q hp))))) obs

def matrixItem (U X R Y : PTm 3) (A b h d V S ρ v : PTm 2) (p N L r t B i : PTm n) :=
  let z := placeKey V p N L t i
  atVector U X Y v b h d A p N L z (inst2 S zero z) i ⋏
    centered R Y b h d (rows U) ρ p N L r z (pairT i z) ⋏
    separatesAt R V (rows U) p N L t z B i

def matrixList (U X R Y : PTm 3) (A b h d V S ρ v : PTm 2) (p N L r t B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift B) ⟶
    matrixItem U X R Y A b h d V S ρ v (Syn.shift p) (Syn.shift N) (Syn.shift L)
      (Syn.shift r) (Syn.shift t) (Syn.shift B) (var 0))

ipra_subst matrixItem
ipra_subst matrixList [Syn.subst_shift,Syn.shift_subst]

theorem place_of_matrices (U X R Y : PTm 3) (A b h d V S ρ v : PTm 2) (p N L r t B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt L N)
    (l : Γ ⊢[PRAAx] matrixList U X R Y A b h d V S ρ v p N L r t B) :
    Γ ⊢[PRAAx] placeList X R Y A b h d V (rows U) ρ v (sample A v) p N L r t B := by
  unfold placeList
  ipra_enter [hi] with [hp,hn] using [subst_placeItem]
  have m := l.allOpen.wk.impE hi
  ipra_scope i sh Δ shifting [p,N,L,t]
  have obs := from_matrix U X Y v b h d A p' N' L' (pairT (firstWord V p' N' t' i) t') _ i hp hn m.andE₁
  exact .andI obs.andE₁ (.andI (.andI obs.andE₂ m.andE₂.andE₁) m.andE₂.andE₂)

theorem count_matrices (U X R Y : PTm 3) (A b h d V S ρ v : PTm 2) (p r k t B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (l : Γ ⊢[PRAAx] matrixList U X R Y A b h d V S ρ v p (succ (r+r)+k) (r+r) r t B) :
    let N := succ (r+r)+k
    Γ ⊢[PRAAx] le (pw p (SpreadDualVolume.upper r k)*B) (pw p (N*N)) :=
  count_place X R Y A b h d V (rows U) ρ v (sample A v) p r k t B hp
    (place_of_matrices U X R Y A b h d V S ρ v _ _ _ _ _ _ hp (le_add_right _ _) l)

#print axioms count_matrices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
