import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalThetaRows

/-! # Weight bounds for the actual theta rows

Use the same filling in every class. An interval of columns can be
tested on its own, so the primary and auxiliary packets can be
charged at different rates. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaRows

open_ipra
open LeanProofs.IPRA.Analysis
open Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalConstantTranspose (weighted_linear)
open RationalIntegralColumns (weightedTail weightedRow)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalWeightedLocal (coefficients subst_coefficients)
open TerminalThetaPolynomial (packetBounds subst_packetBounds class_column)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p w a b g F P d c h N k G X i j r l : PTm n}

def packetRow (p a b g P d N G X r l t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift l) ⟶ le (Syn.shift r) (var 0) ⟶
    packetBounds (Syn.shift p) (Syn.shift a) (Syn.shift b) (Syn.shift g)
      (cell (Syn.shift P) (Syn.shift t) (var 0)) (Syn.shift d)
      (Syn.shift N) (Syn.shift G) (Syn.shift X))

def packetBand (p a b g P d c N G X r l : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift c) ⟶
    packetRow (Syn.shift p) (Syn.shift a) (Syn.shift b) (Syn.shift g) (Syn.shift P)
      (Syn.shift d) (Syn.shift N) (Syn.shift G) (Syn.shift X) (Syn.shift r) (Syn.shift l) (var 0))

ipra_subst packetRow [subst_packetBounds,subst_cell,Syn.subst_shift,Syn.shift_subst]
ipra_subst packetBand [subst_packetRow,Syn.subst_shift,Syn.shift_subst]

theorem packet_at {t : PTm n}
    (src : Γ ⊢[PRAAx] packetBand p a b g P d c N G X r l)
    (ht : Γ ⊢[PRAAx] lt t c) (hj : Γ ⊢[PRAAx] lt j l) (low : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] packetBounds p a b g (cell P t j) d N G X := by
  ipra_specialize src at t as row with [ht] using [packetBand,subst_packetRow]
  ipra_elim row at j with [hj,low] using [packetRow,subst_packetBounds,subst_cell]

theorem weighted_row (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (hf : Γ ⊢[PRAAx] integralRect p (scaleMat w F h N) h N)
    (src : Γ ⊢[PRAAx] packetBand p a b g P d c N G X r l)
    (hl : Γ ⊢[PRAAx] le l k) (hi : Γ ⊢[PRAAx] lt i (h*c))
    (hj : Γ ⊢[PRAAx] lt j l) (low : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] coefficients p (multiply w (multiply (multiply a b) g))
      (cell (polynomials F P d c h N k G X) i j) (succ (width d)) := by
  have pos := Common.pos_of_one_le hh
  have row := (div_mod_at (x := i) pos).andE₂
  have t := Division.quo_lt_of_lt_mul pos hi
  have e := lt_of_lt_of_le hj hl
  ipra_rw [polynomials_at _ _ _ _ _ _ _ _ _ _ _ hi e] using [subst_coefficients]
  exact weighted_linear hp hf row (class_column hp e (packet_at src t hj low))

theorem weighted_band (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (hf : Γ ⊢[PRAAx] integralRect p (scaleMat w F h N) h N)
    (src : Γ ⊢[PRAAx] packetBand p a b g P d c N G X r l) (hl : Γ ⊢[PRAAx] le l k) :
    Γ ⊢[PRAAx] weightedTail p (multiply w (multiply (multiply a b) g))
      (polynomials F P d c h N k G X) (h*c) r l (width d) := by
  unfold weightedTail weightedRow
  ipra_enter [hi,hj,low] with [hp,hh,hf,src,hl] using [subst_prime,subst_integralRect,subst_scaleMat,
    subst_packetBand,subst_cell,subst_polynomials,subst_width,subst_multiply,subst_coefficients]
  exact weighted_row hp hh hf src hl hi hj low

#print axioms weighted_row
#print axioms weighted_band

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaRows
