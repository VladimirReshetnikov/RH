import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectedIndex
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionRowSpan

/-! # Exact local index for the projection comparison

Only the unprojected target and its image in the integral quotient
enter the charge. The optimal clearing operator is computed, so the
input has no choice of a flag, coordinates or eigenvalues. The flag
argument remains a sufficient way to prove this index estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRowIndependence (transpose)
open PolynomialBisection (zle_congr)
open PrimePowerDyadic (cap le_cap)
open Primes (prime)
open RationalIntegralSplitting (head_full recover construct)
open RationalKernelSections (kills_of_rows)
open RationalLocalClearing (projectedTarget rowClearMat optimal_target restrictionCost
  cost_of_target cost_of_retraction)
open RationalLocalLattice (width_le)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricProjector)
open RationalPrimeValuation (nonzero)
open RationalProjectedQuotient (charge charge_eq_cost)
open RationalTriangularDeterminant (diagCellBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P : Projection n}
  {p E T M L C W X : PTm n} {D : FlagData n}

def indexCharge (P : Projection n) (p E T M : PTm n) :=
  charge p P.H P.V (P.constraints (P.excluded E T M) (M*P.b)) P.b P.k (M*P.b)

def indexAt (P : Projection n) (p E T M L : PTm n) :=
  nonzero P.gram ⋏ P.inputs p ⋏ matEq (transpose P.H P.b P.b) P.H P.b P.b ⋏
    P.testRows E T M ⋏ zle (P.indexCharge p E T M) (ZT.ofNat L)

def optimum (P : Projection n) (p : PTm n) :=
  rowClearMat p (projectedTarget p P.H P.V P.F P.b P.k P.d) P.k P.d

theorem cost_of_operator (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] P.setup p) (op : Γ ⊢[PRAAx] P.clearsAt p L C W) :
    Γ ⊢[PRAAx] le (restrictionCost p (metricProjector P.H P.V P.b P.k) P.F P.b P.b P.d) L := by
  unfold clearsAt at op
  ipra_rcases op as ⟨nz,clear,paid,choice⟩
  ipra_cases choice as [int,incl] with [hp,src,nz,clear,paid]
  · exact cost_of_target hp src.andE₁ int nz clear paid
  · exact cost_of_retraction hp src.andE₁ (width_le src.andE₂.andE₁) incl nz clear paid

theorem indexAt_of_rows (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] P.rowSpanSource p E T M D X)
    (price : Γ ⊢[PRAAx] zle (RationalProductValues.total diagCellBody p P.k D.S) (ZT.ofNat L)) :
    Γ ⊢[PRAAx] P.indexAt p E T M L := by
  have h := kernel_of_sections (sections_of_rows hp src)
  have setup := setup_of_kernel h
  have flag := flag_of_ambient hp setup (ambient_of_kernel hp h)
  have paid := cost_of_operator hp setup (clears_of_flag hp flag price)
  have sym := src.andE₂.andE₂.andE₁
  have cost := charge_eq_cost hp src.andE₁ (target_orthogonal E T M sym)
  refine .andI src.andE₁ (.andI src.andE₂.andE₁ (.andI sym (.andI src.andE₂.andE₂.andE₂.andE₁ ?_)))
  exact zle_congr (ZT.toZ_eq cost).symm rfl (le_congr (add_zero _).eqSymm (add_zero _).eqSymm paid)

theorem operator_of_index (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] P.indexAt p E T M L) :
    let A := P.orthogonalInputs (P.excluded E T M) (M*P.b)
    Γ ⊢[PRAAx] A.setup p ⋏ A.clearsAt p L (A.optimum p) zero := by
  let B := P.constraints (P.excluded E T M) (M*P.b)
  unfold indexAt at h
  ipra_rcases h as ⟨nz,input,sym,test,price⟩
  have y := test_orthogonal sym (kills_of_rows test)
  have eq := charge_eq_cost hp nz (target_orthogonal E T M sym)
  have paid := zle_congr (ZT.toZ_eq eq) rfl price
  have opt := optimal_target hp nz (RationalIntegralSplitting.head B (M*P.b) P.b)
    (RationalIntegralSplitting.nullity B (M*P.b) P.b)
  refine .andI (.andI nz (.andI (head_full _ _ _) (.andI (recover (construct _ _ _) y) input))) ?_
  exact .andI opt.andE₂.andE₁ (.andI opt.andE₂.andE₂.andE₁ (.andI
    (zle_congr (ZT.toZ_eq opt.andE₂.andE₂.andE₂).symm rfl paid) (.orI₁ opt.andE₁)))

variable {Δ : List (Fm PTm 1)} {Q : Projection 2} {F : FlagData 2} {U J e Y : PTm 2}
  {N a b l k u c : PTm 1}

def indexTests (Q : Projection 2) (N a b l k u c : PTm 1) (U J e : PTm 2) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    let i := fstT (var 1)
    let x := pairT (var 0) (sndT (var 1))
    let L := cap (var 0) (Syn.shift a) (Syn.shift b) (Syn.shift l) (Syn.shift k) (Syn.shift u) (Syn.shift c)
    (Q.atEntry i x).indexAt (var 0) (inst2 U i x) (inst2 J i x) (inst2 e i x) L)

def optimalEntry (Q : Projection 2) : PTm 2 :=
  (Q.atEntry (fstT (var 1)) (pairT (var 0) (sndT (var 1)))).optimum (var 0)

theorem indexTests_of_rows (hk : Δ ⊢[PRAAx] le one k)
    (h : Δ ⊢[PRAAx] Q.rowSpanTests N a b l k u c U J e F Y) :
    Δ ⊢[PRAAx] Q.indexTests N a b l k u c U J e := by
  unfold indexTests
  ipra_enter [hi,hp] with [hk]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  exact indexAt_of_rows hp t.andE₁ (le_cap hk t.andE₂)

theorem capped_of_index (h : Δ ⊢[PRAAx] Q.indexTests N a b l k u c U J e) :
    let P := Q.orthogonalInputs (Q.excluded U J e) (e*Q.b)
    Δ ⊢[PRAAx] P.cappedOperators N a b l k u c P.optimalEntry zero := by
  dsimp only [cappedOperators,optimalEntry]
  ipra_enter [hi,hp]
  have width (i x : PTm 2) : inst2 (e*Q.b) i x = inst2 e i x * (Q.atEntry i x).b := by
    simp only [inst2,atEntry,PTm.subst_mul]
  rw [orthogonalInputs_at,excluded_at,width]
  exact operator_of_index hp ((h.allOpen.wk.wk.impE hi).impE hp)

#print axioms operator_of_index
#print axioms indexTests_of_rows
#print axioms capped_of_index

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
