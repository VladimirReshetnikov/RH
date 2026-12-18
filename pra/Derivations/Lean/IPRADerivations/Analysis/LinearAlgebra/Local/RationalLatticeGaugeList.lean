import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeGaugeExact
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-!
# The gauge of a finite matrix product

When W has determinant valuation one, the lattice gauge of an
ordered product of integral matrices commuting with W equals
the sum of their gauges. This includes singular products.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalLatticeDivisibility

open_ipra
open Polynomials.Valuations
open RationalCyclicAction (commutes subst_commutes flip commute_id commute_mul)
open RationalLiftChainExchange (matProd subst_matProd matProd_zero matProd_succ)
open RationalLocalModuleLength (isModLattice subst_isModLattice)
open RationalMatrixAlgebra
open RationalPrimeValuation (value subst_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f T : PTm 2} {D : PTm 1} {p W m d x t K : PTm n}

def valuedFactors (f T : PTm 2) (p W m d x t K : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    (integralRect (Syn.shift p) (inst2 f (var 0) (Syn.shift x)) (Syn.shift m) (Syn.shift m) ⋏
     commutes (inst2 f (var 0) (Syn.shift x)) (Syn.shift W) (Syn.shift m) ⋏
     valEq (gauge (Syn.shift p) (Syn.shift W) (Syn.shift m) (Syn.shift d)
       (inst2 f (var 0) (Syn.shift x))) (inst2 T (var 0) (Syn.shift t))))
ipra_subst valuedFactors [subst_integralRect,subst_commutes,subst_valEq,subst_gauge,subst_inst2,
  Syn.subst_shift,Syn.shift_subst]

theorem gauge_matProd (a : Γ ⊢[PRAAx] valid p W m d)
    (w : Γ ⊢[PRAAx] isModLattice p W m one)
    (small : Γ ⊢[PRAAx] ZT.eq (value p (determinant W m)) (ZT.ofNat one))
    (hm : Γ ⊢[PRAAx] le one m) (eq : Γ ⊢[PRAAx] RationalLiftChainExchange.inst1 D x ≐ m)
    (v : Γ ⊢[PRAAx] valuedFactors f T p W m d x t K) :
    let P := matProd f D K x
    Γ ⊢[PRAAx] integralRect p P m m ⋏ commutes P W m ⋏
      valEq (gauge p W m d P) (valSum T K t) := by
  dsimp only
  ipra_binduct_upto K using [subst_integralRect,subst_commutes,subst_matProd,subst_valEq,subst_gauge,
    subst_valSum]
  · ipra_rw [matProd_zero,eq,valSum_zero] using [subst_integralRect,subst_identityMat,subst_commutes,
      subst_valEq,subst_gauge]
    exact .andI (integralRect_identityMat _ _ a.andE₁)
      (.andI (flip (commute_id _ _)) (gauge_identity a hm))
  · ipra_step [ih,hi] with [a,w,small,eq,v] using [subst_integralRect,subst_commutes,subst_matProd,
      subst_valEq,subst_gauge,subst_valSum,subst_valid,subst_isModLattice,ZT.subst_eq,subst_value,
      subst_determinant,ZT.subst_ofNat,RationalLiftChainExchange.subst_inst1,subst_valuedFactors]
    ipra_scope i sh _
    ipra_specialize v at i as b with [hi] using [valuedFactors,subst_integralRect,subst_commutes,
      subst_valEq,subst_gauge,subst_inst2]
    ipra_rw [matProd_succ,eq,valSum_succ] using [subst_integralRect,subst_matMul,subst_commutes,
      subst_valEq,subst_gauge]
    exact .andI (integralRect_matMul _ _ _ _ _ _ a.andE₁ b.andE₁ ih.andE₁)
      (.andI (flip (commute_mul (flip b.andE₂.andE₁) (flip ih.andE₂.andE₁)))
        (valEq_trans (gauge_mul_eq a w small ih.andE₂.andE₁ b.andE₁ ih.andE₁)
          (valEq_trans (valAdd_comm _ _) (valAdd_congr ih.andE₂.andE₂ b.andE₂.andE₂))))

#print axioms gauge_matProd

end LeanProofs.IPRA.Analysis.RationalLatticeDivisibility
