import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalRemainder
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! Construct the corrected element D · G^u · Z in a single rational monic
quotient.  Its multiplication matrix has a determinant independent of the
place.  Convolution and monic division give the norm identity even when
the defining polynomial has no rational roots. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedElement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (power powerF power_zero power_succ)
open GaussianRationalRoundedPower (qone_power)
open GaussianRationalSyntheticDivision (qmul_congr)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed embed_one embed_congr embed_equal embed_multiply
  embed_eq_iff scalarOne)
open RationalMonicConvolutionNorm (norm_multiply_remainder)
open RationalMonicScalarNorm (norm multiplicationMatrix subst_norm)
open RationalMonicSplitProduct (productRemainder product_remainder_shape)
open RationalPrimeValuation (nonzero value congr_value value_power value_multiply)
open RationalScalarPowerGaussianEmbedding (power_embedding)
open TerminalLocalRemainder (iterate shape start advance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def element (F D G Z m u : PTm n) :=
  productRemainder F (productRemainder F D (iterate F G m scalarOne u) m) Z m

def matrix (F D G Z m u : PTm n) :=
  multiplicationMatrix F (element F D G Z m u) m

theorem shaped (F D G Z m u : PTm n) :
    Γ ⊢[PRAAx] rowShape (element F D G Z m u) m zero :=
  product_remainder_shape _ _ _ _

private theorem product (F G H m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (hh : Γ ⊢[PRAAx] rowShape H m zero) :
    Γ ⊢[PRAAx] embed (norm F (productRemainder F G H m) m) ≐
      qmul (embed (norm F G m)) (embed (norm F H m)) :=
  (embed_equal _ _ (norm_multiply_remainder F G H m hm len hf hg hh)).eqTrans (embed_multiply _ _)

private theorem congr_norm (F m : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] embed (norm F A m) ≐ embed (norm F B m) := by
  apply embed_congr
  ipra_congr (norm (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl F,h,.eqRefl m]

theorem norm_power (F G m u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) :
    Γ ⊢[PRAAx] embed (norm F (iterate F G m scalarOne u) m) ≐ power (embed (norm F G m)) u := by
  ipra_induct_upto u (by trivial)
  · refine (congr_norm F m (start F G m scalarOne)).eqTrans ?_
    refine (embed_equal _ _ (TerminalLocalConstant.scalar F m scalarOne hm hf)).eqTrans ?_
    exact (power_embedding scalarOne m).eqTrans
      ((congrAp2 powerF (.eqRefl m) embed_one).eqTrans
        ((qone_power m).eqTrans (power_zero _).eqSymm))
  · ipra_step [ih,_hu] with [hm,len,hf,hg] using [subst_length,subst_rowShape]
    refine (congr_norm _ _ (advance _ _ _ _ _)).eqTrans ?_
    refine (product _ _ _ _ hm len hf (shape _ _ _ _ _) hg).eqTrans ?_
    exact (qmul_congr ih (.eqRefl _)).eqTrans (power_succ _ _).eqSymm

theorem factorization (F D G Z m u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hd : Γ ⊢[PRAAx] rowShape D m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (hz : Γ ⊢[PRAAx] rowShape Z m zero) :
    Γ ⊢[PRAAx] embed (norm F (element F D G Z m u) m) ≐
      qmul (qmul (embed (norm F D m)) (power (embed (norm F G m)) u)) (embed (norm F Z m)) := by
  have pow := norm_power F G m u hm len hf hg
  have first := product F D (iterate F G m scalarOne u) m hm len hf hd (shape _ _ _ _ _)
  exact (product F _ Z m hm len hf (product_remainder_shape _ _ _ _) hz).eqTrans
    (qmul_congr (first.eqTrans (qmul_congr (.eqRefl _) pow)) (.eqRefl _))

theorem valuation (p F D G Z m u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (hz : Γ ⊢[PRAAx] rowShape Z m zero)
    (nd : Γ ⊢[PRAAx] nonzero (norm F D m)) (ng : Γ ⊢[PRAAx] nonzero (norm F G m))
    (nz : Γ ⊢[PRAAx] nonzero (norm F Z m)) :
    let q := norm F (element F D G Z m u) m
    Γ ⊢[PRAAx] nonzero q ⋏ ZT.eq (value p q)
      (value p (norm F D m)+ZT.ofNat u*value p (norm F G m)+value p (norm F Z m)) := by
  intro q
  let U := RationalScalarPowerGaussianEmbedding.power (norm F G m) u
  let R := multiply (norm F D m) U
  have e := factorization F D G Z m u hm len hf hd hg hz
  have read := (embed_multiply R (norm F Z m) (Γ := Γ)).eqTrans (qmul_congr
    ((embed_multiply (norm F D m) U).eqTrans (qmul_congr (.eqRefl _) (power_embedding _ _))) (.eqRefl _))
  have pow := value_power p _ u hp ng
  have first := value_multiply p _ U hp nd pow.andE₁
  have last := value_multiply p R _ hp first.andE₁ nz
  have v := congr_value p q _ hp last.andE₁ ((embed_eq_iff _ _).iffMp (e.eqTrans read.eqSymm))
  refine .andI v.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq v.andE₂,ZT.toZ_eq last.andE₂,ZT.toZ_add,ZT.toZ_eq first.andE₂,
    ZT.toZ_add,ZT.toZ_eq pow.andE₂,ZT.toZ_add,ZT.toZ_add]

#print axioms factorization
#print axioms valuation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedElement
