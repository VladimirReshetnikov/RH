import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantAction
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicBasisTest
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalWeightedQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaCosts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRatios

/-! # Local theta tests from the two input ratios

For each denominator the quotient field supplies a nonzero norm.
Pay for its last Smith factor only at primes where the norm is not
a unit. The two ratios can use different branches at the same prime.
The numerator of an unused auxiliary ratio may be zero. -/

set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 9400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (append subst_append subst_length)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalMonicReduction (subst_singleton)
open Primes (prime)
open RationalDivision (divide)
open RationalGaussianEmbedding (scalarOne)
open RationalMonicQuotient (quotient subst_quotient weighted_unit weighted_smith)
open RationalMonicScalarNorm (norm multiplicationMatrix)
open RationalPrimeValuation (value nonzero)
open RationalWeightedLocal (weighted)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCrossScalar (rows shaped subst_rows)
open TerminalLatticeCyclic (normalized)
open TerminalQuotientDomain (domain)
open TerminalQuotientKernel (zeroAt)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q F A B m : PTm n}

namespace TerminalLatticeSample

def ratioPrice (p q F A B m : PTm n) :=
  let R := rows F m
  rowShape A m zero ⋏ rowShape B m zero ⋏ neg (zeroAt B m) ⋏
  RationalIntegralCompanion.rows p B m ⋏
  ((ZT.eq (value p (norm R B m)) (ZT.ofNat zero) ⋏ RationalWeightedCompanion.rows p q A m) ⋎
    RationalWeightedCompanion.rows p (divide q (RationalMonicQuotient.cost p R B m)) A m)

theorem weighted_ratio (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (field : Γ ⊢[PRAAx] domain (rows F m) m)
    (f : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p F m)
    (src : Γ ⊢[PRAAx] ratioPrice p q F A B m) :
    Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p q (quotient (rows F m) A B m) m := by
  dsimp only [ratioPrice] at src
  ipra_rcases src as ⟨ha,hb,nz,b,price⟩
  have hf := shaped (Γ := Γ) F m
  have int := RationalMonicBasisTest.field p F m f
  have reg := TerminalQuotientDomain.full _ _ _ hm (sequence_length TerminalCrossScalar.body m F)
    hf hb field nz
  have det := RationalDeterminantAction.det_nonzero (A := multiplicationMatrix (rows F m) B m)
    (m := m) reg
  ipra_cases price as [unit,smith] with [hp,hm,hf,ha,hb,int,b,det]
  · exact weighted_unit hp hm hf ha hb int b det unit.andE₁ unit.andE₂
  · exact weighted_smith hp hm hf ha hb int b det smith

#print axioms weighted_ratio

end TerminalLatticeSample

namespace TerminalIndexStack.ThetaCosts

open TerminalLatticeSample (polynomial ratioData ratioList ratio_addresses ratioPrice weighted_ratio)

variable (u : ThetaCosts n) (a : Data 1) (L A B X Y tail r : PTm 1) (p x : PTm n)

def factor (a : Data 1) (A B : PTm 1) (x : PTm n) :=
  let m := scalarAt a.degree x
  quotient (rows (scalarAt (normalized a.generator a.degree) x) m) (scalarAt A x) (scalarAt B x) m

theorem factor_addresses :
    let T := scalarAt (append (ratioList a L A B X Y) tail) x
    let b := ratioData a L
    Γ ⊢[PRAAx] polynomial T (scalarAt b.gamma x) ≐ factor a A B x ⋏
      polynomial T (scalarAt b.volume x) ≐ factor a X Y x := by
  simpa only [factor,ratioList,ratioData,scalarAt,subst_quotient,subst_rows,subst_length,
    subst_append,subst_singleton,PTm.subst_succ] using
    ratio_addresses (Γ := Γ) (scalarAt L x) (factor a A B x) (factor a X Y x) (scalarAt tail x)

theorem common_of_factors
    (left : Γ ⊢[PRAAx] u.left.extraBounds a (append (ratioList a L A B X Y) tail) r a.conjugate p x)
    (right : Γ ⊢[PRAAx] u.right.extraBounds a (append (ratioList a L A B X Y) tail) r a.original p x)
    (hl : Γ ⊢[PRAAx] nonzero u.left.extra) (hr : Γ ⊢[PRAAx] nonzero u.right.extra)
    (hn : Γ ⊢[PRAAx] nonzero u.volume) (unit : Γ ⊢[PRAAx] weighted p u.volume scalarOne)
    (g : Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p u.gamma (factor a A B x) (scalarAt a.degree x))
    (z : Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p u.volume (factor a X Y x) (scalarAt a.degree x)) :
    Γ ⊢[PRAAx] u.common (ratioData a L) (append (ratioList a L A B X Y) tail) r p x := by
  have addr := factor_addresses (Γ := Γ) a L A B X Y tail x
  refine .andI left (.andI right (.andI hl (.andI hr (.andI ?_ (.andI hn (.andI unit ?_))))))
  · ipra_rw [addr.andE₁] using [RationalWeightedLocal.subst_coefficients]
    exact g
  · ipra_rw [addr.andE₂] using [RationalWeightedLocal.subst_coefficients]
    exact z

theorem common_of_ratios (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (field : Γ ⊢[PRAAx] domain
      (rows (scalarAt (normalized a.generator a.degree) x) (scalarAt a.degree x)) (scalarAt a.degree x))
    (f : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p
      (scalarAt (normalized a.generator a.degree) x) (scalarAt a.degree x))
    (left : Γ ⊢[PRAAx] u.left.extraBounds a (append (ratioList a L A B X Y) tail) r a.conjugate p x)
    (right : Γ ⊢[PRAAx] u.right.extraBounds a (append (ratioList a L A B X Y) tail) r a.original p x)
    (hl : Γ ⊢[PRAAx] nonzero u.left.extra) (hr : Γ ⊢[PRAAx] nonzero u.right.extra)
    (hn : Γ ⊢[PRAAx] nonzero u.volume) (unit : Γ ⊢[PRAAx] weighted p u.volume scalarOne)
    (g : Γ ⊢[PRAAx] ratioPrice p u.gamma (scalarAt (normalized a.generator a.degree) x)
      (scalarAt A x) (scalarAt B x) (scalarAt a.degree x))
    (z : Γ ⊢[PRAAx] ratioPrice p u.volume (scalarAt (normalized a.generator a.degree) x)
      (scalarAt X x) (scalarAt Y x) (scalarAt a.degree x)) :
    Γ ⊢[PRAAx] u.common (ratioData a L) (append (ratioList a L A B X Y) tail) r p x :=
  u.common_of_factors a L A B X Y tail r p x left right hl hr hn unit
    (weighted_ratio hp hm field f g) (weighted_ratio hp hm field f z)

#print axioms factor_addresses
#print axioms common_of_factors
#print axioms common_of_ratios

end TerminalIndexStack.ThetaCosts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
