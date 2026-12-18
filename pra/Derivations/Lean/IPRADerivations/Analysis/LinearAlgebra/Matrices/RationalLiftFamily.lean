import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftLogarithm
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmFactors

/-! # Archimedean charges for a family of lift compressions

The reference metric, embedding, operator and scalar may all depend
on the lift index. The same correction program is used at every prime.
-/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (positive subst_positive)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalLogarithmRate (under subst_under under_weaken scalarFactors)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalPositiveDefiniteEquivalence (loewnerLe subst_loewnerLe)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

structure Lift (n : ℕ) where
  H : PTm n
  V : PTm n
  U : PTm n
  m : PTm n
  k : PTm n
  M : PTm n

namespace Lift

variable {n : ℕ} {Γ : List (Fm PTm n)} {N u D z : PTm n}

def atEntry (L : Lift 2) (i u : PTm n) : Lift n :=
  ⟨inst2 L.H i u, inst2 L.V i u, inst2 L.U i u,
    inst2 L.m i u, inst2 L.k i u, inst2 L.M i u⟩

def factor (L : Lift n) := multiplier L.H L.V L.U L.m L.k L.M

theorem factor_at (L : Lift 2) (i u : PTm n) :
    inst2 L.factor i u = (L.atEntry i u).factor :=
  subst_multiplier _ _ _ _ _ _ _

def gram (L : Lift n) := determinant (metricGram L.H L.V L.m L.k) L.k

def energy (L : Lift n) (x D : PTm n) (a b price : ZT n) :=
  symmetric L.H L.m ⋏ positivePivots L.H L.m ⋏ nonzero L.gram ⋏
  nonzero (determinant (pairing L.H L.V L.U L.m L.k) L.k) ⋏ positive x ⋏
  loewnerLe (metricGram L.H (matMul L.U L.V L.m L.m L.k) L.m L.k)
    (scaleMat (multiply x x) (metricGram L.H L.V L.m L.k) L.k L.k) L.k ⋏
  under (zabs (numeratorOf x)) (denominatorOf x) D a ⋏
  under (zabs (numeratorOf L.M)) (denominatorOf L.M) D b ⋏
  zle (ZT.ofNat L.k*(a+b)) price

theorem under_factor {L : Lift n} {x : PTm n} {a b price : ZT n}
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] L.energy x D a b price) :
    Γ ⊢[PRAAx] under (zabs (numeratorOf L.factor)) (denominatorOf L.factor) D price := by
  unfold energy gram at h
  ipra_rcases h as ⟨hs,hp,hg,ha,hx,bound,small,other,cost⟩
  exact under_weaken hd (under_multiplier_of_energy hd hs hp hg ha hx bound small other) cost

def energies (L : Lift 2) (x : PTm 2) (a b A : ZB) (N u D z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    (L.atEntry (var 0) (Syn.shift u)).energy (inst2 x (var 0) (Syn.shift u)) (Syn.shift D)
      (a.val (var 0) (Syn.shift z)) (b.val (var 0) (Syn.shift z)) (A.val (var 0) (Syn.shift z)))

ipra_subst energies [Syn.subst_shift,Syn.shift_subst,energy,gram,atEntry,subst_symmetric,
  subst_positivePivots,subst_nonzero,subst_determinant,subst_metricGram,subst_pairing,subst_positive,
  subst_loewnerLe,subst_matMul,subst_scaleMat,subst_multiply,subst_under,subst_zabs,
  subst_numeratorOf,subst_denominatorOf,ZT.subst_mul,ZT.subst_ofNat,ZT.subst_add,
  subst_inst2,ZB.subst_val]

theorem scalarFactors_of_energy {L : Lift 2} {x : PTm 2} {a b A : ZB}
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] L.energies x a b A N u D z) :
    Γ ⊢[PRAAx] scalarFactors L.factor A N u D z := by
  unfold scalarFactors
  ipra_enter [hi]
  rw [factor_at]
  exact under_factor (Order.shift_one_le hd).wk (h.allOpen.wk.impE hi)

#print axioms factor_at
#print axioms under_factor
#print axioms scalarFactors_of_energy

end Lift

end LeanProofs.IPRA.Analysis.RationalLiftCompression
