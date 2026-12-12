import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedElement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossScalar

/-! Construct one rational matrix from the two blocks of the completed
basis and the two global height multipliers. The monic modulus and the
multipliers are flat rational coefficient lists. Only the crossed Gram
determinant is needed, so the blocks may be rectangular. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open GaussianPolynomialMonicNorm (input)
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (power)
open Primes (prime)
open RationalDeterminantPrimeProduct (determinant_numerator_positive)
open RationalGaussianEmbedding (embed)
open RationalMonicScalarNorm (norm multiplicationMatrix inverseCheck norm_nonzero)
open RationalPrimeValuation (value nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalCrossGram (gram)
open TerminalCrossScalar (rows scalar shaped ready)

structure Data (n : ℕ) where
  modulus : PTm n
  degree : PTm n
  left : PTm n
  right : PTm n
  rowCount : PTm n
  columnCount : PTm n
  entryDegree : PTm n
  gamma : PTm n
  volume : PTm n

namespace Data

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Data n)

def F := rows a.modulus a.degree
def G := rows a.gamma a.degree
def Z := rows a.volume a.degree
def pairing := gram a.left a.right a.entryDegree a.rowCount a.columnCount
def D := scalar a.modulus a.degree a.pairing a.columnCount (a.entryDegree+a.entryDegree)
def auxiliary (r : PTm n) := monus a.columnCount r
def H (r : PTm n) := TerminalCorrectedElement.element a.F a.D a.G a.Z a.degree (a.auxiliary r)
def A (r : PTm n) := multiplicationMatrix a.F (a.H r) a.degree
def q (r : PTm n) := determinant (a.A r) a.degree

theorem input_at (r : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree) :
    Γ ⊢[PRAAx] input a.F (a.H r) a.degree zero zero :=
  .andI hm (.andI (shaped _ _) (TerminalCorrectedElement.shaped _ _ _ _ _ _))

theorem factors (r : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree) :
    Γ ⊢[PRAAx] embed (a.q r) ≐
      qmul (qmul (embed (norm a.F a.D a.degree))
        (power (embed (norm a.F a.G a.degree)) (a.auxiliary r))) (embed (norm a.F a.Z a.degree)) :=
  TerminalCorrectedElement.factorization a.F a.D a.G a.Z a.degree (a.auxiliary r) hm
    (sequence_length _ _ _) (shaped _ _) (ready _ _ _ _ _ hm).andE₂.andE₂ (shaped _ _) (shaped _ _)

def unitTest (X Y : PTm n) := inverseCheck a.F X (rows Y a.degree) a.degree ≐ one

theorem unit (X Y : PTm n) (h : Γ ⊢[PRAAx] a.unitTest X Y) :
    Γ ⊢[PRAAx] nonzero (norm a.F X a.degree) :=
  determinant_numerator_positive (multiplicationMatrix a.F X a.degree) a.degree
    (norm_nonzero a.F X (rows Y a.degree) a.degree h)

theorem places (p r U V W : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hd : Γ ⊢[PRAAx] a.unitTest a.D U)
    (hg : Γ ⊢[PRAAx] a.unitTest a.G V) (hz : Γ ⊢[PRAAx] a.unitTest a.Z W) :
    Γ ⊢[PRAAx] nonzero (a.q r) ⋏ ZT.eq (value p (a.q r))
      (value p (norm a.F a.D a.degree) + ZT.ofNat (a.auxiliary r) * value p (norm a.F a.G a.degree)
        + value p (norm a.F a.Z a.degree)) :=
  TerminalCorrectedElement.valuation p a.F a.D a.G a.Z a.degree (a.auxiliary r) hp hm
    (sequence_length _ _ _) (shaped _ _) (ready _ _ _ _ _ hm).andE₂.andE₂ (shaped _ _) (shaped _ _)
    (a.unit _ _ hd) (a.unit _ _ hg) (a.unit _ _ hz)

#print axioms input_at
#print axioms factors
#print axioms places

end Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGram
