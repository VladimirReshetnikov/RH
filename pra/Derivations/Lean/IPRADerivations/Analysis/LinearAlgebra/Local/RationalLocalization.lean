import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalizedDenominator
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalScaleDescent
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeCoordinates

/-! # Testing integrality at every prime of a finite order above p

Clear p from the denominator one factor at a time. If the scaled
column has nonzero residue, take a nonzero multiple with prime
annihilator K. A denominator outside K clearing the original column
must kill this multiple, a contradiction. The residue algebra may
have nilpotents. -/

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBorderScale (border)
open RationalCosetCode (latticeMem subst_latticeMem)
open RationalIntegralBlocks (integerRect subst_integerRect integer_regular integral_of_integer)
open RationalIntegralRepresentation (orderData subst_orderData prime_ideal_above prime_multiple
  residuePlace subst_residuePlace idealKernel subst_idealKernel)
open RationalLocalInversion (clearMatExp)
open RationalLocalModuleLength (pPow subst_pPow)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_mul_left)
open RationalStarAlgebraTraceForm (algMul subst_algMul regRep inRegAlg_regRep algCoords_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a h D X Z U b i : PTm n}

theorem residue_denominator (hp : Γ ⊢[PRAAx] prime p)
    (ord : Γ ⊢[PRAAx] orderData E a h D)
    (u : Γ ⊢[PRAAx] integerRect U h one ⋏ residuePlace E h p (algMul E h Z U))
    (diff : Γ ⊢[PRAAx] modAt p one (scaleMat (pPow p (succ i)) X h one) Z h one)
    (ib : Γ ⊢[PRAAx] integerRect b h one)
    (prod : Γ ⊢[PRAAx] integerRect (algMul E h b X) h one) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E (identityMat h) h (algMul E h Z U) p) h b := by
  have alg := ord.andE₁.andE₁
  have base := ord.andE₂.andE₁
  have reg := inRegAlg_regRep E a h b alg.andE₁
  have scaled := bound_mono (ZT.ofNat_le (Common.one_le_succ i))
    (scaled_bound (succ i) hp (integral_of_integer hp prod))
  have bz := transfer hp (of_equal hp (scaleMat_mul_left _ _ _ _ _ _) scaled)
    (leftAt hp (integral_of_integer hp (integer_regular base ib)) diff)
  have eq := eqAt (k := one) hp (algCoords_regRep E a h b alg.andE₁)
  exact (vanishes_iff_member hp ord u.andE₂ reg ib eq).iffMp
    (annihilate_multiple hp alg base reg u.andE₁ bz)

private theorem local_contradiction (hp : Γ ⊢[PRAAx] prime p)
    (ord : Γ ⊢[PRAAx] orderData E a h D) (test : Γ ⊢[PRAAx] allLocalized p E a h X)
    (u : Γ ⊢[PRAAx] integerRect U h one ⋏ residuePlace E h p (algMul E h Z U))
    (diff : Γ ⊢[PRAAx] modAt p one (scaleMat (pPow p (succ i)) X h one) Z h one) :
    Γ ⊢[PRAAx] Fm.bot := by
  have k := prime_ideal_above ord (le_trans Common.one_le_two hp.andE₁) u.andE₂
  have loc := localizedAt_of_all test k
  unfold localizedAt clearsAt at loc
  ipra_obtain ⟨ib,out,prod⟩ := loc with [hp,ord,u,diff] using [subst_prime,subst_orderData,
    subst_integerRect,subst_residuePlace,subst_algMul,subst_modAt,subst_scaleMat,subst_pPow,
    subst_latticeMem,subst_idealKernel,subst_identityMat]
  exact out.impE (residue_denominator hp ord u diff ib prod)

theorem localized_step (hp : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] orderData E a h D)
    (test : Γ ⊢[PRAAx] allLocalized p E a h X)
    (iw : Γ ⊢[PRAAx] integralRect p (scaleMat (pPow p (succ i)) X h one) h one) :
    Γ ⊢[PRAAx] integralRect p (scaleMat (pPow p i) X h one) h one := by
  refine cancel_next_scale hp ?_
  obtain ⟨Z,lift⟩ := integer_lift hp iw
  have bz := border_iff_bound hp ord.andE₂.andE₂.andE₂.andE₂ lift.andE₁
  have cases : Γ ⊢[PRAAx] latticeMem (border p h) h Z ⋎ neg (latticeMem (border p h) h Z) :=
    eq_or_ne _ _
  ipra_cases cases as [zeroZ,nz] with [hp,ord,test,lift,bz]
  · exact from_difference hp lift.andE₂ (bz.iffMp zeroZ)
  obtain ⟨U,u⟩ := prime_multiple ord hp lift.andE₁ (.impI (nz.wk.impE (bz.wk.iffMpr .hyp0)))
  exact .botE _ (local_contradiction hp ord test u lift.andE₂)

theorem localized_descent (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ord : Γ ⊢[PRAAx] orderData E a h D) (test : Γ ⊢[PRAAx] allLocalized p E a h X) :
    Γ ⊢[PRAAx] integralRect p (scaleMat (pPow p i) X h one) h one ⟶ bound p X h one (ZT.ofNat zero) := by
  ipra_binduct i using [subst_integralRect,subst_scaleMat,subst_pPow,subst_bound]
  · exact .impI (zero_scale_bound hp.wk .hyp0)
  · ipra_step [ih] with [hp,ord,test] using [subst_prime,subst_orderData,subst_allLocalized,
      subst_integralRect,subst_scaleMat,subst_pPow,subst_bound]
    exact .impI (ih.wk.impE (localized_step hp.wk ord.wk test.wk .hyp0))

theorem integral_of_allLocalized (hp : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] orderData E a h D)
    (wf : Γ ⊢[PRAAx] wellFormedRect X h one) (test : Γ ⊢[PRAAx] allLocalized p E a h X) :
    Γ ⊢[PRAAx] integralRect p X h one :=
  integral_of_bound hp wf ((localized_descent (clearMatExp p X h one) hp ord test).impE
    (integral_of_scaled_bound (s := ⟨zero,clearMatExp p X h one⟩) hp (clear_bound X h one hp)))

theorem integral_iff_allLocalized (hp : Γ ⊢[PRAAx] prime p)
    (ord : Γ ⊢[PRAAx] orderData E a h D) (wf : Γ ⊢[PRAAx] wellFormedRect X h one) :
    Γ ⊢[PRAAx] Fm.iff (integralRect p X h one) (allLocalized p E a h X) :=
  .iffI (.impI (allLocalized_of_integral hp.wk ord.wk .hyp0))
    (.impI (integral_of_allLocalized hp.wk ord.wk wf.wk .hyp0))

#print axioms residue_denominator
#print axioms localized_step
#print axioms localized_descent
#print axioms integral_of_allLocalized
#print axioms integral_iff_allLocalized

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
