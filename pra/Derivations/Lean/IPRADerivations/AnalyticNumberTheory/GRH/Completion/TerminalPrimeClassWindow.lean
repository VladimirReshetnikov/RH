import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowFactorial
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowPrimeLayers

/-! # Three product bounds at the selected far cutoff

The class product retains the projected higher prime powers and needs
one less power of the scale in its error allowance. The layer product
retains primes only and has exactly the original allowance. The
factorial bound is equivalent to the class bound after multiplying
by the positive correction factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open PrimeRemainderAdmissibleRanks (nearRank admissible_rank_bounds)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor cofinal_guards)
open PrimeRemainderPairedIntegerWindow (paired_integer_window)
open PrimeRemainderPairedNearBound (selectedCutoff)
open PrimeRemainderWindowMultiplicity
  (classBound factorialBound factorial_iff_class layerBound productBound_of_class productBound_of_layers)
open TerminalGainScalarCofinalClock (selected_bounds)

variable {Γ : List (Fm PTm 1)}

def singleClassProduct (s : PrimeRemainderPairedSourceConfiguration.Inputs) (n t : PTm 1) :=
  let cfg := atNear s n t
  let Y := selectedCutoff cfg one zero
  classBound s.twist s.leftModulus n Y cfg.geometry.scale (nearRank n)

theorem product_of_single_class (s : PrimeRemainderPairedSourceConfiguration.Inputs) (n t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n)
    (bound : Γ ⊢[PRAAx] singleClassProduct s n t) :
    Γ ⊢[PRAAx] singleProduct s n t := by
  let cfg := atNear s n t
  let Y := selectedCutoff cfg one zero
  ipra_rcases cofinal_guards s n t large as ⟨_,scale,_,hq,_,high,_⟩
  have win := paired_integer_window cfg one zero srcF srcG scale (le_refl _)
    (le_congr (zero_mul _).eqSymm (.eqRefl _) (zero_le _))
  have near := selected_bounds s n t one zero srcF srcG large (le_refl _) (zero_le _)
  exact productBound_of_class s.twist s.leftModulus n Y cfg.geometry.scale (nearRank n)
    near.andE₁ near.andE₂.andE₁ (admissible_rank_bounds n near.andE₁).andE₁
    (by ipra_le 62497 + sl high) hq win.andE₁.andE₂ bound

def singleFactorial (s : PrimeRemainderPairedSourceConfiguration.Inputs) (n t : PTm 1) :=
  let cfg := atNear s n t
  let Y := selectedCutoff cfg one zero
  factorialBound s.twist s.leftModulus n Y cfg.geometry.scale (nearRank n)

theorem class_of_single_factorial (s : PrimeRemainderPairedSourceConfiguration.Inputs) (n t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n)
    (bound : Γ ⊢[PRAAx] singleFactorial s n t) :
    Γ ⊢[PRAAx] singleClassProduct s n t := by
  let cfg := atNear s n t
  have near := selected_bounds s n t one zero srcF srcG large (le_refl _) (zero_le _)
  exact (factorial_iff_class s.twist s.leftModulus n (selectedCutoff cfg one zero)
    cfg.geometry.scale (nearRank n) near.andE₁ near.andE₂.andE₁).andE₁.impE bound

#print axioms class_of_single_factorial

def singleLayerProduct (s : PrimeRemainderPairedSourceConfiguration.Inputs) (n t : PTm 1) :=
  let cfg := atNear s n t
  let Y := selectedCutoff cfg one zero
  layerBound s.twist s.leftModulus n Y cfg.geometry.scale (nearRank n)

theorem product_of_single_layers (s : PrimeRemainderPairedSourceConfiguration.Inputs) (n t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n)
    (bound : Γ ⊢[PRAAx] singleLayerProduct s n t) :
    Γ ⊢[PRAAx] singleProduct s n t := by
  let cfg := atNear s n t
  have near := selected_bounds s n t one zero srcF srcG large (le_refl _) (zero_le _)
  exact productBound_of_layers s.twist s.leftModulus n (selectedCutoff cfg one zero)
    cfg.geometry.scale (nearRank n) near.andE₁ near.andE₂.andE₁ bound

#print axioms product_of_single_class
#print axioms product_of_single_layers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
