import IPRADerivations.Algebra.FiniteSeries.WordTowerProjection
import IPRADerivations.Algebra.FiniteSeries.WordRootFourierCopies
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerFrame

/-! # A lifted Fourier matrix for a monic tower

The root and the normalizing scalar are lifted separately. Work over
any packed presentation so that the coefficient operations used in
the tower and those used to define the rows agree by construction. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open ModularArithmetic (primePowerInverse frameInverse frame_inverse_reduces)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Foundations.SequenceImageArray (arrayImage subst_arrayImage)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def towerGenerator (p k a f N D R S : PTm n) :=
  let q := pw p k
  let F := D*a
  let t := basis q F one
  let u := packedEval q F R S t a (derivativeInverse p a f)
  newtonRoot q F R S (succ a) (monicWordSeq p a f N) t u (D*k)

def towerRoot (p k a f N D R S H : PTm n) :=
  packedEval (pw p k) (D*a) R S (towerGenerator p k a f N D R S) a (rootAt p a f zero zero H k)

def projectedRoot (p a f g G r T H : PTm n) :=
  let w := coeffPower p G r T (basis p G one) (pw p a)
  packedEval p G r T w a (fieldRoot p a f g zero H)

omit [Coefficients] in
ipra_subst towerGenerator [subst_packedEval,subst_derivativeInverse,subst_basis,subst_newtonRoot,
  subst_monicWordSeq,pw]
omit [Coefficients] in
ipra_subst towerRoot [subst_packedEval,subst_towerGenerator,subst_rootAt,pw]
omit [Coefficients] in
ipra_subst projectedRoot [subst_packedEval,subst_fieldRoot,subst_coeffPower,subst_basis,pw]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]
  {p k a f g N D I U V H b t : PTm n}

theorem tower_fourier_rows (S T Q K w : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p a f) (eq : Γ ⊢[PRAAx] f ≐ g)
    (hk : Γ ⊢[PRAAx] le one k) (ha : Γ ⊢[PRAAx] le two a)
    (hI : Γ ⊢[PRAAx] le one I) (cut : Γ ⊢[PRAAx] le I D)
    (width : Γ ⊢[PRAAx] le I (pw p a))
    (size : Γ ⊢[PRAAx] lt (succ (D*a)) N)
    (inv :
      let q := pw p k
      let F := D*a
      let R := towerPacket p k a f N D U
      Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (hH : Γ ⊢[PRAAx] le one H) (div : Γ ⊢[PRAAx] dvd H (WordField.size p a))
    (hb : Γ ⊢[PRAAx] neg (dvd p b)) (ht : Γ ⊢[PRAAx] neg (dvd p t)) :
    let q := pw p k
    let F := D*a
    let G := I*a
    let R := towerPacket p k a f N D U
    let r := truncatedPacket p a f N I
    let Y := towerRoot p k a f N D R S H
    let B := projectedRoot p a f g G r T H
    let M := copyMatrix q F Q H w (fourierTable q F R S Q H Y K (primePowerInverse p k (b*t)))
    let C := copyMatrix p G Q H w (fourierTable p G r T Q H B K (frameInverse p b t))
    Γ ⊢[PRAAx] arrayImage (composeBody projectBody packedEvalBody) M C
      (projectionData p F G r T) (w*H) (Q*w) := by
  intro q F G R r Y B M C
  have hp := prime_of_test h.andE₁
  have data := tower_projection f U S T hp.andE₁ hk ha hI cut size
  have small := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right a hI)
  have big := le_trans small (mul_le_mul_right a cut)
  have haN := lt_of_le_of_lt (le_trans big (le_succ_self _)) size
  have root := embed_root_at S zero T zero h hk (le_trans ha big) (.eqRefl _) size
    (le_trans ha small) (.eqRefl _) hI (eq_add_of_le cut).eqSymm ha haN width inv hH div
  have maps := embed_fourier_copies Q K w (le_trans Common.one_le_two data.andE₁)
    (le_trans Common.one_le_two hp.andE₁) root data.andE₂.andE₂.andE₂
    (frame_inverse_reduces hp hk hb ht)
  have agree : Γ ⊢[PRAAx] projectedRoot p a f g G r T H ≐ projectedRoot p a f f G r T H := by
    ipra_rw [← eq] using [subst_projectedRoot]
  dsimp only [C,B]
  ipra_rw [agree] using [subst_arrayImage,subst_copyMatrix,subst_fourierTable]
  exact maps.andE₂.andE₁

#print axioms tower_fourier_rows

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
