import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedDivision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedOrbit

/-! Compute the p-free part of the product of denominators of
the coefficient column. Integer proximity of these rescaled
mixed traces gives all charged observations. No factorization
at any other prime is used. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric)
open RationalGaussianEmbedding (embed embed_congr)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalDeterminantPrimeIntegral (integral)
open RationalMatrixProductDeterminant (product product_cell product_cell_embedding)
open TerminalGeneratorCoefficients (small column)
open TerminalTraceRecovery (trace hankel)
open TerminalInverseColumn (read)
open TerminalLatticeChart (tracks)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open Valuation (val pw_val_pos cof_eq_succ_pred cof_not_dvd)
open TerminalLatticeChart (nearInteger)

def cofactor (p R : PTm n) := quo R (pw p (val p R))

def cleared (p B Z m i : PTm n) :=
  scaled (cofactor p (spacing Z m)) (moment B Z m i)

def integerRow (p B Z m D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ nearInteger
    (cleared (Syn.shift p) (Syn.shift B) (Syn.shift Z) (Syn.shift m) (var 0)) (Syn.shift D))

def integerOrbit (p B X m L D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ integerRow (Syn.shift p) (Syn.shift B)
    (orbit (Syn.shift X) (Syn.shift m) (var 0)) (Syn.shift m) (Syn.shift D))

ipra_subst cofactor [FactorVector.subst_val]
ipra_subst cleared
ipra_subst integerRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst integerOrbit [Syn.subst_shift,Syn.shift_subst]

theorem at_cofactor (p B Z m i D : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one D) (w : Γ ⊢[PRAAx] nearInteger (cleared p B Z m i) D) :
    Γ ⊢[PRAAx] nearby p (moment B Z m i) (spacing Z m) D := by
  have h := Common.pos_of_one_le (RationalFiniteSum.denominator_positive (Γ := Γ) coefficient m Z)
  exact from_integer _ _ _ _ _ hp (Common.one_le_of_pos (cof_eq_succ_pred hp.andE₁ h))
    (cof_not_dvd hp.andE₁ h) (Division.quo_le_self (pw_val_pos hp.andE₁)) hd
    (GaussianRationalFiniteSum.sum_canonical _ _ _) w

theorem integer_test (p B Z m D : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one D) (w : Γ ⊢[PRAAx] integerRow p B Z m D) :
    Γ ⊢[PRAAx] test p B Z m D := by
  unfold test
  ipra_enter [hi] with [hp,hd,w] using [Fermat.subst_prime]
  ipra_scope i sh Δ shifting [p,B,Z,m,D]
  ipra_specialize w at i as a with [hi] using [integerRow]
  exact at_cofactor _ _ _ _ _ _ hp hd a

theorem integer_readings (p B X m L D : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one D) (w : Γ ⊢[PRAAx] integerOrbit p B X m L D) :
    Γ ⊢[PRAAx] readings p B X m L D := by
  unfold readings
  ipra_enter [hj] with [hp,hd,w] using [Fermat.subst_prime]
  ipra_scope j sh Δ shifting [p,B,X,m,L,D]
  ipra_specialize w at j as a with [hj] using [integerOrbit]
  exact integer_test _ _ _ _ _ hp hd a

#print axioms integer_readings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
