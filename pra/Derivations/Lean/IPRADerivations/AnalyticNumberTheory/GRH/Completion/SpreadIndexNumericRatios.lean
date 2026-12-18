import IPRADerivations.Analysis.Polynomials.Products.RationalCoefficientValuation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexComputedRatios

/-! # Five signed comparisons for the local determinant test

At each exceptional prime, compare the basis expenses with the allowance,
then test one coefficient of each computed quotient. The scalar test uses
the negative of the sum of the two auxiliary expenses. The volume receives
the balance after the first selected column. -/

set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalLocalClearing (Readout)
open RationalMatrixValuation (optimalScale_value)
open RationalPrimeValuation (nonzero value value_ratio)
open RationalWeightedLocal (fits coefficients_iff_exponent quotient_value reciprocal_value)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCrossScalar (rows)
open TerminalIndexSplit (scalar)
open TerminalIndexStack.ThetaCosts (factor atExceptions)
open TerminalLatticeCyclic (normalized)
open TerminalLatticeSample (ratioData ratioList weighted_ratio)
open TerminalQuotientDomain (domain)
open TerminalTraceGram (Data)

namespace TerminalIndexStack.BasisExponents

variable {n : ℕ} {Γ : List (Fm PTm n)} {p x : PTm n} {z : ZT n}
variable (u : BasisExponents n) (a : Data 1) (L A B X Y r C : PTm 1) (t : Readout n)

def gammaExponent (p x : PTm n) :=
  let c := value p (filling a p x)
  (-u.left.auxiliary c) - u.right.auxiliary c

theorem gamma_value (x B : PTm n) (z : ZT n) (hp : Γ ⊢[PRAAx] prime p) :
    let g := (u.costs a p x B z).gamma
    Γ ⊢[PRAAx] nonzero g ⋏ ZT.eq (value p g) (u.gammaExponent a p x) := by
  let f := filling a p x
  have hf : Γ ⊢[PRAAx] nonzero f ⋏ ZT.eq (value p f) (value p f) :=
    .andI (optimalScale_value _ _ _ hp).andE₁ (ZT.derive rfl)
  have left := u.left.auxiliary_value (first a p x B) hp hf
  have right := u.right.auxiliary_value (first a p x B) hp hf
  exact quotient_value hp (reciprocal_value hp left) right

def numericTests (p x : PTm n) (z : ZT n) :=
  let c := scalarAt C x
  let m := scalarAt a.degree x
  let b := computed a L A B X Y r C p x
  b.budget a t p x c z ⋏ fits p (factor a A B x) m (b.gammaExponent a p x) ⋏
    fits p (factor a X Y x) m (z - b.initial a p x c)

theorem numeric_of_signed (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (field : Γ ⊢[PRAAx] domain
      (rows (scalarAt (normalized a.generator a.degree) x) (scalarAt a.degree x)) (scalarAt a.degree x))
    (f : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p
      (scalarAt (normalized a.generator a.degree) x) (scalarAt a.degree x))
    (src : Γ ⊢[PRAAx] signedTests a L A B X Y r C t p x z) :
    Γ ⊢[PRAAx] numericTests a L A B X Y r C t p x z := by
  let b := computed a L A B X Y r C p x
  let w := b.costs a p x (scalarAt C x) z
  have vol : Γ ⊢[PRAAx] nonzero w.volume ⋏
      ZT.eq (value p w.volume) (z - b.initial a p x (scalarAt C x)) := value_ratio _ _ _ hp
  refine .andI src.andE₁ (.andI ?_ ?_)
  · exact (coefficients_iff_exponent _ _ hp (b.gamma_value a x (scalarAt C x) z hp)).iffMp
      (weighted_ratio hp hm field f src.andE₂.andE₁)
  · exact (coefficients_iff_exponent _ _ hp vol).iffMp (weighted_ratio hp hm field f src.andE₂.andE₂)

theorem choice_of_numeric (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] numericTests a L A B X Y r C t p x z) :
    let b := computed a L A B X Y r C p x
    let w := b.costs a p x (scalarAt C x) z
    Γ ⊢[PRAAx] w.basisChoice (ratioData a L) (ratioList a L A B X Y) r C t
      p (scalar p z) x (inverse a t p x) := by
  intro b w
  have vol : Γ ⊢[PRAAx] nonzero w.volume ⋏
      ZT.eq (value p w.volume) (z - b.initial a p x (scalarAt C x)) := value_ratio _ _ _ hp
  exact b.choice_of_factors a L A B X Y r C t hp src.andE₁
    (packet_bounds a (a.basisCut (ratioList a L A B X Y) r C) r x hp)
    ((coefficients_iff_exponent _ _ hp (b.gamma_value a x (scalarAt C x) z hp)).iffMpr src.andE₂.andE₁)
    ((coefficients_iff_exponent _ _ hp vol).iffMpr src.andE₂.andE₂)

#print axioms gamma_value
#print axioms numeric_of_signed
#print axioms choice_of_numeric

end TerminalIndexStack.BasisExponents

namespace SpreadRamifiedIndex

open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalIndexStack (BasisExponents)

variable {Γ : List (Fm PTm 1)}

namespace OrbitWitness

variable (w : OrbitWitness) (S : Inputs) (t D A B X Y : PTm 1)

def numericTests :=
  w.atRatios S t D A B X Y (BasisExponents.numericTests w.profile w.frame.cut A B X Y
    (w.selectedRank S t D) (w.selectedBasis S t D) w.src.tests.target (var 0) (var 1)
    (w.basisAllowance S t D))

theorem localBasis_of_numeric (h : Γ ⊢[PRAAx] w.numericTests S t D A B X Y) :
    let u := w.packetExponents S t D A B X Y
    Γ ⊢[PRAAx] (w.withRatios A B X Y).localBasis S t D (w.basisCosts S t D u) w.basisInverse := by
  intro u
  unfold localBasis atExceptions
  ipra_enter [hi,hp,bad]
  exact BasisExponents.choice_of_numeric w.profile w.frame.cut A B X Y (w.selectedRank S t D)
    (w.selectedBasis S t D) w.src.tests.target (p := var 0) (x := var 1)
    (z := w.basisAllowance S t D) hp (((h.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

#print axioms localBasis_of_numeric

end OrbitWitness

namespace RegularWitness

variable (w : RegularWitness) (S : Inputs) (t D A B X Y : PTm 1)

def numericTests :=
  w.ratioTestsAt S t D A B X Y (w.orbit.packetExponents S t D A B X Y)
    (w.orbit.numericTests S t D A B X Y)

theorem determinant_of_numeric (h : Γ ⊢[PRAAx] w.numericTests S t D A B X Y) :
    Γ ⊢[PRAAx] (w.computedRatios S t D A B X Y).determinantTests S t D :=
  w.determinant_of_places S t D A B X Y (w.orbit.packetExponents S t D A B X Y) h
    (fun _ => w.orbit.localBasis_of_numeric S t D A B X Y)

#print axioms determinant_of_numeric

end RegularWitness

end SpreadRamifiedIndex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
