import IPRADerivations.Algebra.FiniteSeries.StandardOppositePoint
import IPRADerivations.Algebra.FiniteSeries.WordRootEmbedding

/-! # Mapping the opposite-order root into the larger monic algebra

Use the same ramification index on both sides of the projection.
A width at most p² fits the full Frobenius period because the degree
of the residue field is even and positive. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic

open_ipra
open Coefficients
open WordPacket
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis generatorRelation)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open OppositeOrder (order dyadic_even dvd_norm_sub_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H k j I N U V : PTm n}

theorem embed_opposite_root (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hH : Γ ⊢[PRAAx] le one H)
    (nd : Γ ⊢[PRAAx] neg (dvd p H))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) H)
    (hI : Γ ⊢[PRAAx] le one I) (width : Γ ⊢[PRAAx] le I (pw p two))
    (size : Γ ⊢[PRAAx] lt (succ (I * order p H)) N)
    (inv :
      let a := order p H
      let F := I * a
      let A := monicWordSeq p a (firstMonicIrreducibleWord p a) N
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A I (coeffScale q F p U))
      Γ ⊢[PRAAx] coeffMul q F R zero U V ≐ coeffUnit q F R zero) :
    let a := order p H
    let f := firstMonicIrreducibleWord p a
    let F := I * a
    let A := monicWordSeq p a f N
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A I (coeffScale q F p U))
    let u := packedEval q F R zero (basis q F one) a (derivativeInverse p a f)
    let W := newtonRoot q F R zero (succ a) A (basis q F one) u (I * k)
    let r := generatorRelation p F (substitutionVector p F N A I (coeffZero p F))
    let x := pairT (pairT p F) (packedEvalData p F r zero (basis p F one) F)
    let w := coeffPower p F r zero (basis p F one) (pw p a)
    Γ ⊢[PRAAx] embedsRoot q a (oppositeRelation p H k) zero F R zero W (oppositeRoot p H k) H x
      (packedEval p F r zero w a (fieldRoot p a f f zero H)) := by
  have cop := gcd_prime hp nd
  have even := dyadic_even hH cop small large
  have pos : Γ ⊢[PRAAx] le one (order p H) := Common.one_le_succ _
  have ha := dvd_le_of_pos even (Common.pos_of_one_le pos)
  have lower := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (order p H) hI)
  have hF := le_trans ha lower
  have haN := lt_of_le_of_lt (le_trans lower (le_succ_self _)) size
  have base := le_trans Common.one_le_two hp.andE₁
  exact embed_root_at zero zero zero zero (WordField.first_valid hp pos) hk hF (.eqRefl _) size
    hF (.eqRefl _) hI (add_zero I) ha haN (le_trans width (pw_le_pw_exp base ha)) inv hH
    (dvd_norm_sub_one base hH cop even)

#print axioms embed_opposite_root

end LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic
