import IPRADerivations.Analysis.Polynomials.Products.RationalGramDenominators
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalIntegralDeterminant
import IPRADerivations.Analysis.Polynomials.Products.RationalIntegralReduction
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicBasisTest

/-! The local certificate for the exact pair of polynomial tables.
At primes outside the original coefficient denominators only a
strictly negative signed cap can require a local check. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 5700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalPair

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeProductHeight (signedCap)
open RationalPolynomialGram (gram subst_gram)
open RationalScalarRows (scalar shaped)
open RationalMonicBasisTest (field test)
open RationalIntegralBuffers (coefficients)
open RationalIntegralCompanion (rows)
open RationalGramDenominators (total outside)
open RationalIntegralGram (matrix gram_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def element (F m P Q h k d : PTm n) := scalar F m (gram P Q d h k) k (d+d)

def exception (p F m P Q h k d : PTm n) (e : ZT n) :=
  dvd p (total F m P Q h k d) ⋎ lt e.pos e.neg

def condition (p F m P Q h k d S : PTm n) (e : ZT n) :=
  exception p F m P Q h k d e ⟶ test p F (element F m P Q h k d) m S e

def checks (F m P Q h k d T C S : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift C) ⟶ prime (var 0) ⟶ condition (var 0)
    (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift Q) (Syn.shift h) (Syn.shift k)
    (Syn.shift d) (Syn.shift S) (signedCap (Syn.shift T) (var 0)))

ipra_subst RationalScalarRows.scalar [RationalScalarRows.subst_rows,RationalScalarRows.subst_data,
  RationalPolynomialMonicHornerReductionGaussianEmbedding.subst_remainder]
ipra_subst element [subst_scalar,subst_gram]

theorem neutral (p F m P Q h k d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (f : Γ ⊢[PRAAx] coefficients p F m) (left : Γ ⊢[PRAAx] matrix p P h k d)
    (right : Γ ⊢[PRAAx] matrix p Q h k d) :
    Γ ⊢[PRAAx] rows p (element F m P Q h k d) m := by
  have entries := gram_integral _ _ _ _ _ _ hp left right
  have determinant := RationalIntegralDeterminant.output _ _ _ _ hp entries
  exact RationalIntegralReduction.output _ _ _ _ _ hp hm (shaped _ _) (shaped _ _)
    (field _ _ _ f) (field _ _ _ determinant)

theorem at_prime (p F m P Q h k d S : PTm n) (e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (tests : Γ ⊢[PRAAx] condition p F m P Q h k d S e) :
    Γ ⊢[PRAAx] test p F (element F m P Q h k d) m S e := by
  ipra_cases (lt_or_le e.pos e.neg) as [negative,nonnegative] with [hp,hm,tests]
  · exact tests.impE (.orI₂ negative)
  ipra_by_cases bad : dvd p (total F m P Q h k d) with *
  · exact tests.impE (.orI₁ bad)
  have inputs := outside p F m P Q h k d hp bad
  have output := neutral _ _ _ _ _ _ _ _ hp hm inputs.andE₁ inputs.andE₂.andE₁ inputs.andE₂.andE₂
  exact .andI inputs.andE₁ (.orI₁ (.andI nonnegative output))

theorem on_basis (F m P Q h k d T C S : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (tests : Γ ⊢[PRAAx] checks F m P Q h k d T C S) :
    Γ ⊢[PRAAx] RationalMonicBasisTest.checks F (element F m P Q h k d) m T C S := by
  unfold RationalMonicBasisTest.checks
  ipra_enter [hi,hp] with [hm] using [subst_element]
  exact at_prime _ _ _ _ _ _ _ _ _ _ hp hm ((tests.allOpen.wk.wk.impE hi).impE hp)

#print axioms on_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalPair

namespace LeanProofs.IPRA.Analysis.RationalMonicGram

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalPair
  (element exception condition checks subst_scalar subst_element neutral at_prime on_basis)

end LeanProofs.IPRA.Analysis.RationalMonicGram
