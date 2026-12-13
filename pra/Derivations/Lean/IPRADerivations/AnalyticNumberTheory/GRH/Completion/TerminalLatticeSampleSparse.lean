import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePrimeGap

/-! Derive a complete comparison row using the p-part of
the actual orbit spacing. An entire row of integer probes can be
omitted when that p-part is one. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open TerminalCrossScalar (rows subst_rows)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open TerminalLatticeSource (linearGap subst_linearGap targetTable subst_targetTable
  price_paid shared_error rowMargin rowMargin_pos finiteCost subst_finiteCost certified_window
  positiveReadings window integers subst_integers observed subst_observed)
open TerminalLatticeMixed (spacing subst_spacing coefficient orbit subst_orbit action subst_action coordinates
  numerical subst_numerical sampleAt subst_sampleAt sample_of_table requestAt subst_requestAt
  target_divides dividesRow subst_dividesRow)
open TerminalLatticeCyclic (moments)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sparseReading (p c F G m j B : PTm n) :=
  let X := action c (rows F m) G m
  let Q := part p (spacing (orbit X m j) m)
  lt one Q ⟶ TerminalLatticeMixed.observed (TerminalLatticeMixed.multiplier p X m j) B (coordinates c G m B) m j (linearGap Q)

ipra_subst sparseReading [subst_rows]

private theorem use_reading (J B Y m i j Q : PTm n)
    (s : Γ ⊢[PRAAx] lt one Q ⟶ TerminalLatticeMixed.observed J B Y m j (TerminalLatticeSource.linearGap Q))
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] lt one Q ⟶ TerminalLatticeChart.nearInteger
      (TerminalLatticeMixed.scaled J (TerminalLatticeMixed.joint B Y m i j)) (linearGap Q) := by
  ipra_enter [required] with [s,hi]
  have t := s.impE required
  ipra_elim t at i with [hi] using [TerminalLatticeMixed.observed]

theorem sparse_row (p c F G m L j B : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] lt j L)
    (num : Γ ⊢[PRAAx] numerical G m B (targetTable F G m L) j
      (requestAt p c (rows F m) G m one (rowMargin (action c (rows F m) G m) m L) j))
    (s : Γ ⊢[PRAAx] sparseReading p c F G m j B) :
    Γ ⊢[PRAAx] sampleAt p c (rows F m) G B m one (rowMargin (action c (rows F m) G m) m L) j := by
  have dv := target_divides c (moments F m) (rows F m) G m L j hj
  refine sample_of_table _ _ _ _ _ _ _ _ _ _ (rowMargin_pos _ _ _) (.andI num ?_)
  unfold TerminalLatticeMixed.arithmeticRow
  ipra_enter [hi] with [hp,hj,num,s,dv] using [Fermat.subst_prime,subst_rows,subst_dividesRow,
    TerminalLatticeCyclic.subst_moments,RationalArithmetic.subst_multiply]
  ipra_scope i sh Δ shifting [p,c,F,G,m,L,j,B]
  ipra_specialize num at i as e with [hi] using [numerical]
  ipra_specialize dv at i as div with [hi] using [dividesRow]
  let X := action c' (rows F' m') G' m'
  have h := price_paid p' X m' j' one L' hj
  have hd := TerminalLatticeMixed.positive (Γ := Δ) (TerminalLatticeMixed.multiplier p' X m' j') m' one _ (rowMargin_pos X m' L')
  have d := shared_error _ _ _ _ _ _ _ _ _ hd e
  have hr := RationalFiniteSum.denominator_positive (Γ := Δ) coefficient m' (orbit X m' j')
  have a := use_reading (TerminalLatticeMixed.multiplier p' X m' j') B' (coordinates c' G' m' B') m' i j'
    (part p' (spacing (orbit X m' j') m')) s hi
  exact charged_part p' (spacing (orbit X m' j') m') c' j'
    (GaussianPolynomialDeterminantTerms.cell (targetTable F' G' m' L') i j') _ _ hp hr div h d a

#print axioms sparse_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
