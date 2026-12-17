import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRamifiedBudget

/-! # Restriction to the integral preimage of a level map

For joint columns with integral source coordinates, test integrality
after one additional map W. The column clearing matrix for W generates
exactly this preimage and its determinant valuation is the clearing cost. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open PolynomialBisection (zle_congr)
open RationalLocalClearing (clearCost colClearMat subst_colClearMat colClearMat_integral
  colClearMat_det_val colClearMat_clears colClearMat_universal_factor)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p H V F W T m s d f k X β : PTm n}

def onPreimage (p H V F W T m s d f k : PTm n) :=
  let Y := matMul (Syn.shift F) (var 0) (Syn.shift s) (Syn.shift s) (Syn.shift s)
  Fm.all (joint (Syn.shift T) (Syn.shift s) (Syn.shift d) (Syn.shift f) (var 0) (Syn.shift s) ⟶
    integralRect (Syn.shift p) Y (Syn.shift s) (Syn.shift s) ⟶
    integralRect (Syn.shift p) (matMul (Syn.shift W) Y
      (Syn.shift k) (Syn.shift s) (Syn.shift s)) (Syn.shift k) (Syn.shift s) ⟶
    integralRect (Syn.shift p) (matMul (matMul (Syn.shift H) (Syn.shift V) (Syn.shift m)
      (Syn.shift m) (Syn.shift s)) (var 0) (Syn.shift m) (Syn.shift s) (Syn.shift s))
      (Syn.shift m) (Syn.shift s))

ipra_subst onPreimage [Syn.shift_subst,Syn.subst_shift,subst_joint,subst_integralRect,subst_matMul]

theorem preimage_at (h : Γ ⊢[PRAAx] onPreimage p H V F W T m s d f k)
    (hx : Γ ⊢[PRAAx] joint T s d f X s)
    (hi : Γ ⊢[PRAAx] integralRect p (matMul F X s s s) s s)
    (hw : Γ ⊢[PRAAx] integralRect p (matMul W (matMul F X s s s) k s s) k s) :
    Γ ⊢[PRAAx] integralRect p (matMul (matMul H V m m s) X m s s) m s := by
  ipra_elim h at X with [hx,hi,hw] using [onPreimage,subst_joint,subst_integralRect,subst_matMul]

theorem priced_clear (hp : Γ ⊢[PRAAx] prime p)
    (price : Γ ⊢[PRAAx] le (clearCost p W k s) β) :
    Γ ⊢[PRAAx] pricedRestriction p (colClearMat p W k s) s β := by
  have det := colClearMat_det_val p W k s hp
  have bound : Γ ⊢[PRAAx] zle (ZT.ofNat (clearCost p W k s)) (ZT.ofNat β) :=
    le_congr (add_zero _).eqSymm (add_zero β).eqSymm price
  exact .andI (colClearMat_integral _ _ _ _ hp) (.andI det.andE₁
    (zle_congr (ZT.toZ_eq det.andE₂).symm rfl bound))

theorem onGenerated_preimage {K l : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] integralRect p K s l)
    (hw : Γ ⊢[PRAAx] integralRect p (matMul W K k s l) k l)
    (h : Γ ⊢[PRAAx] onPreimage p H V F W T m s d f k) :
    Γ ⊢[PRAAx] onGenerated p H V F K T m s d f l := by
  unfold onGenerated restrictedAt
  ipra_enter [hx,hb,he] with [hp,hi,hw,h] using [subst_prime,subst_onPreimage,
    subst_integralRect,subst_joint,subst_matEq,subst_matMul]
  refine preimage_at h hx ?_ ?_
  · exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _) he
      (integralRect_matMul _ _ _ _ _ _ hp hi hb)
  · exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
      (matEq_trans (matMul_congr_right _ _ _ _ he) (matEq_symm (matMul_assoc _ _ _ _ _ _ _)))
      (integralRect_matMul _ _ _ _ _ _ hp hw hb)

theorem onRamified_preimage (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] onPreimage p H V F W T m s d f k) :
    Γ ⊢[PRAAx] onRamified p H V F (colClearMat p W k s) T m s d f :=
  onGenerated_preimage hp (colClearMat_integral _ _ _ _ hp) (colClearMat_clears _ _ _ _ hp) h

theorem onPreimage_of_clear (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] onRamified p H V F (colClearMat p W k s) T m s d f) :
    Γ ⊢[PRAAx] onPreimage p H V F W T m s d f k := by
  dsimp only [onPreimage]
  ipra_enter [hx,hi,hw] with [hp,h] using [subst_prime,subst_onRamified,subst_colClearMat,
    subst_joint,subst_integralRect,subst_matMul]
  have factor := colClearMat_universal_factor _ _ _ _ _ _ hp hi hw
  exact ramified_at h hx factor.andE₁ factor.andE₂

#print axioms priced_clear
#print axioms onRamified_preimage
#print axioms onPreimage_of_clear

end LeanProofs.IPRA.Analysis.RationalCyclicAction
