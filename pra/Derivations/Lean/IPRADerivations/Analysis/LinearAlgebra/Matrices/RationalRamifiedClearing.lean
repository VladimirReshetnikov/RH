import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicImage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicBudget
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictionCarry
import IPRADerivations.Core.SpecializeTactic

/-! # Clearing a cyclic difference map on a restricted source

The local mapping property is used only for columns annihilated by
all the orbit sums. In the source frame the columns must also lie
in the specified sublattice. Pulling that restriction back through
the differences costs at most its determinant valuation. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalFullRankSolver (fullColumns leftInverse)
open RationalLocalClearing (restrictionCarry restrictionCoords restriction_factor
  restriction_cost clearCost)
open RationalMatrixAlgebra
open RationalPrimeValuation (value nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p T d f H V F U m s X B β : PTm n}

def restrictedAt (p H V F U m s k X : PTm n) :=
  Fm.all (integralRect (Syn.shift p) (var 0) (Syn.shift k) (Syn.shift s) ⟶
    matEq (matMul (Syn.shift F) (Syn.shift X) (Syn.shift s) (Syn.shift s) (Syn.shift s))
      (matMul (Syn.shift U) (var 0) (Syn.shift s) (Syn.shift k) (Syn.shift s))
      (Syn.shift s) (Syn.shift s) ⟶
    integralRect (Syn.shift p) (matMul (matMul (Syn.shift H) (Syn.shift V) (Syn.shift m)
      (Syn.shift m) (Syn.shift s)) (Syn.shift X) (Syn.shift m) (Syn.shift s) (Syn.shift s))
      (Syn.shift m) (Syn.shift s))

/-- The image of the k given columns contains the source coordinates
of the ramified inputs on which the test is required. -/
def onGenerated (p H V F U T m s d f k : PTm n) :=
  Fm.all (joint (Syn.shift T) (Syn.shift s) (Syn.shift d) (Syn.shift f) (var 0) (Syn.shift s) ⟶
    restrictedAt (Syn.shift p) (Syn.shift H) (Syn.shift V) (Syn.shift F) (Syn.shift U)
      (Syn.shift m) (Syn.shift s) (Syn.shift k) (var 0))

abbrev onRamified (p H V F U T m s d f : PTm n) :=
  onGenerated p H V F U T m s d f s

ipra_subst restrictedAt [Syn.shift_subst,Syn.subst_shift,subst_integralRect,subst_matEq,subst_matMul]
ipra_subst onGenerated [Syn.shift_subst,Syn.subst_shift,subst_joint,subst_restrictedAt]

ipra_subst onRamified [subst_onGenerated]

theorem ramified_at {k : PTm n} (h : Γ ⊢[PRAAx] onGenerated p H V F U T m s d f k)
    (hx : Γ ⊢[PRAAx] joint T s d f X s)
    (hb : Γ ⊢[PRAAx] integralRect p B k s)
    (he : Γ ⊢[PRAAx] matEq (matMul F X s s s) (matMul U B s k s) s s) :
    Γ ⊢[PRAAx] integralRect p (matMul (matMul H V m m s) X m s s) m s := by
  ipra_specialize h at X as good with [hx] using [onGenerated,subst_joint,subst_restrictedAt]
  ipra_elim good at B with [hb,he] using [restrictedAt,subst_integralRect,subst_matEq,subst_matMul]

theorem ramified_of_factor {k l K D : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] onGenerated p H V F U T m s d f k)
    (hd : Γ ⊢[PRAAx] integralRect p D k l)
    (eq : Γ ⊢[PRAAx] matEq K (matMul U D s k l) s l) :
    Γ ⊢[PRAAx] onGenerated p H V F K T m s d f l := by
  unfold onGenerated restrictedAt
  ipra_enter [hx,hb,he] with [hp,h,hd,eq] using
    [LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime,subst_onGenerated,
      subst_integralRect,subst_joint,subst_matEq,subst_matMul]
  have e := matEq_trans he (matEq_trans (matMul_congr_left _ _ _ _ eq) (matMul_assoc _ _ _ _ _ _ _))
  exact ramified_at h hx (integralRect_matMul _ _ _ _ _ _ hp hd hb) e

theorem localMap_apply (H V D F C m s : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (localMap H (matMul V D m s s) F m s) C m s s)
      (matMul (matMul H V m m s) (matMul D (matMul (leftInverse F s s) C s s s) s s s) m s s)
      m s := by
  let J := leftInverse F s s
  refine matEq_trans (matMul_assoc _ J C m s s s) ?_
  exact matEq_trans (matMul_congr_left _ m s s (matEq_symm (matMul_assoc H V D m m s s)))
    (matMul_assoc _ _ _ _ _ _ _)

theorem ramified_cost (hp : Γ ⊢[PRAAx] prime p)
    (rank : Γ ⊢[PRAAx] fullColumns F s s)
    (h : Γ ⊢[PRAAx] integralGauges p F T s f)
    (e : Γ ⊢[PRAAx] commuting T s f) (per : Γ ⊢[PRAAx] periodic T s d f)
    (iu : Γ ⊢[PRAAx] integralRect p U s s)
    (nz : Γ ⊢[PRAAx] nonzero (determinant U s))
    (price : Γ ⊢[PRAAx] zle (value p (determinant U s)) (ZT.ofNat β))
    (test : Γ ⊢[PRAAx] onRamified p H V F U T m s d f) :
    Γ ⊢[PRAAx] le (clearCost p (localMap H (matMul V (product T s f) m s s) F m s) m s) β := by
  let D := product T s f
  let J := leftInverse F s s
  let W := localMap F D F s s
  let C := restrictionCarry p U W s
  let X := matMul D (matMul J C s s s) s s s
  have hx := joint_image T s d f (matMul J C s s s) X s e per (matEq_refl X s s)
  have coords := restriction_factor W hp nz
  have he := matEq_trans (matMul_assoc (Γ := Γ) (matMul F D s s s) J C s s s s)
    (matMul_assoc F D (matMul J C s s s) s s s s)
  have ok := ramified_at test hx coords.andE₁ (matEq_trans (matEq_symm he) coords.andE₂)
  apply restriction_cost hp iu nz price (gauge_product hp rank h)
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (localMap_apply H V D F C m s) ok

#print axioms ramified_of_factor
#print axioms ramified_at
#print axioms ramified_cost

end LeanProofs.IPRA.Analysis.RationalCyclicAction
