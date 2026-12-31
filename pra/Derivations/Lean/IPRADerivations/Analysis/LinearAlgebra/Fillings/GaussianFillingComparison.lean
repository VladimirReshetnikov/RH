import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingGramApproximation
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEnergyOrder
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianGramComparison

/-! # The filling operator bound from diagonal comparisons

The only test on a transformed input is a scalar inequality on
grouped products of column energies. The original inputs determine
the uniform error numerator. Choose the precision separately for
each vector tested on the original operator. -/

set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianFillingOccupancy (assigned subst_assigned)
open GaussianMatrixEnergy (errorNumerator subst_errorNumerator squaredGain
  subst_squaredGain squaredGain_of_gram_distances approximateGains exact_gain nonnegative_with_error)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalArithmetic (add subst_add)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalFillingProductAction (fillingValid subst_fillingValid
  retainedFillingCount subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D A E W d M y N R Q : PTm n} {g : PTm 2}

def errorCost (D A d N : PTm n) :=
  errorNumerator (retainedFillingCount D d) (variation N (familyCap D A d) d two)

def energyBounds (g : PTm 2) (D E W d M y N R : PTm n) :=
  Fm.all (le one (var 0) ⟶ groupedUpper g (Syn.shift D)
    (energyLists (Syn.shift E) (representatives (Syn.shift E) (Syn.shift W) (Syn.shift M) (var 0))
      (Syn.shift M) (Syn.shift N)) (Syn.shift d) (Syn.shift M) (Syn.shift y) (Syn.shift R))

ipra_subst errorCost
ipra_subst energyBounds [Syn.shift_subst,Syn.subst_shift,subst_groupedUpper,subst_energyLists,
  subst_representatives]

theorem gain_at_precision (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hn : Γ ⊢[PRAAx] dimensions D d N) (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (a : Γ ⊢[PRAAx] assigned g d M y A W) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (hq : Γ ⊢[PRAAx] le one Q)
    (b : Γ ⊢[PRAAx] groupedUpper g D (energyLists E (representatives E W M Q) M N) d M y R) :
    let k := retainedFillingCount D d
    Γ ⊢[PRAAx] squaredGain (operator D A d) k k (add R (fraction (errorCost D A d N) Q)) := by
  have cap := familyCap_spec (Γ := Γ) D A d
  have dist := operator_gram_approximation hd hn cap.andE₁ hq cap.andE₂
  have bound := operator_representative_energy_le hd hn a h b
  exact squaredGain_of_representatives hd hq (nonnegative_with_error _ hq hr)
    (squaredGain_of_gram_distances hq dist bound)

theorem squaredGain_of_energyBounds (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hn : Γ ⊢[PRAAx] dimensions D d N) (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (a : Γ ⊢[PRAAx] assigned g d M y A W) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (b : Γ ⊢[PRAAx] energyBounds g D E W d M y N R) :
    let k := retainedFillingCount D d
    Γ ⊢[PRAAx] squaredGain (operator D A d) k k R := by
  apply exact_gain (C := errorCost D A d N)
  unfold approximateGains
  ipra_enter [hq] with [hd,hn,hr,a,h,b] using [subst_fillingValid,subst_dimensions,subst_rationalLE,
    subst_scalarZero,subst_assigned,subst_assignedDimensions,subst_energyBounds,subst_errorCost,
    subst_operator,subst_retainedFillingCount]
  ipra_scope Q sh Δ
  refine gain_at_precision hd hn hr a h hq ?_
  ipra_elim b at Q with [hq] using [energyBounds,subst_groupedUpper,subst_energyLists,subst_representatives]

#print axioms subst_errorCost
#print axioms subst_energyBounds
#print axioms gain_at_precision
#print axioms squaredGain_of_energyBounds

end LeanProofs.IPRA.Analysis.GaussianFillingAction
