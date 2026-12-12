import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexBilateral

/-! A power-basis test for a single determinant change. Check the
same monic remainder in both multiplication orders, then clear
the coefficients of the inverse determinant at the outer power. -/

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open Primes (prime)
open RationalGaussianEmbedding (scalarOne)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicSplitProduct (productRemainder)
open TerminalIndexedAction (action subst_action)
open TerminalIndexedMatrix (same mul lift trans symm compose refl subst_same)
open TerminalInverseColumn (represented)
open TerminalLocalProfile (operator)
open TerminalLocalRemainder (iterate shape)
open TerminalWeightedCompanion (rows)
open TerminalWeightedScalar (matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_rows (p c F U m P : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hu : Γ ⊢[PRAAx] rowShape U m zero)
    (f : Γ ⊢[PRAAx] TerminalLocalCompanion.rows p F m)
    (digits : Γ ⊢[PRAAx] rows p c (iterate F U m scalarOne P) m) :
    Γ ⊢[PRAAx] matrix p c (operator (multiplicationMatrix F U m) m P) m := by
  have e := TerminalLatticeAction.powered F U m P hm len hf hu
  unfold TerminalLatticeAction.law TerminalIndexedAction.power at e
  have v := shape (Γ := Γ) F U m scalarOne P
  have rep := represented F (iterate F U m scalarOne P) m hm hf v
  exact transfer (p := p) (c := c) (X := operator (multiplicationMatrix F U m) m P)
    (Y := multiplicationMatrix F (iterate F U m scalarOne P) m) (m := m)
    (symm (trans rep e)) (TerminalWeightedStandard.matrix p c F (iterate F U m scalarOne P) m hp hm hf v f digits)

private theorem represented_action (F X m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hx : Γ ⊢[PRAAx] rowShape X m zero) :
    Γ ⊢[PRAAx] same (lift (multiplicationMatrix F X m) m) (action F X m) m :=
  represented F X m hm hf hx

private theorem product (F X U Y m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hx : Γ ⊢[PRAAx] rowShape X m zero)
    (hu : Γ ⊢[PRAAx] rowShape U m zero) (hy : Γ ⊢[PRAAx] rowShape Y m zero)
    (eq : Γ ⊢[PRAAx] X ≐ productRemainder F U Y m) :
    Γ ⊢[PRAAx] factor (multiplicationMatrix F X m) (multiplicationMatrix F U m)
      (multiplicationMatrix F Y m) m := by
  have t : Γ ⊢[PRAAx] same (action F X m) (action F (productRemainder F U Y m) m) m := by
    ipra_rw [eq] using [subst_same,subst_action]
    exact refl _ _
  have f := trans t (TerminalIndexedAction.product F U Y m hm len hf)
  have a := represented_action F X m hm hf hx
  have b := compose (represented_action F U m hm hf hu) (represented_action F Y m hm hf hy)
  unfold factor
  exact trans (trans a f) (symm b)

def restore (p F X U Y m P : PTm n) (l : ZT n) :=
  X ≐ productRemainder F U Y m ⋏ X ≐ productRemainder F Y U m ⋏
    rows p (scalar p l) (iterate F U m scalarOne P) m

theorem of_restore (p F X U Y m P : PTm n) (l : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hx : Γ ⊢[PRAAx] rowShape X m zero)
    (hu : Γ ⊢[PRAAx] rowShape U m zero) (hy : Γ ⊢[PRAAx] rowShape Y m zero)
    (f : Γ ⊢[PRAAx] TerminalLocalCompanion.rows p F m)
    (h : Γ ⊢[PRAAx] restore p F X U Y m P l) :
    Γ ⊢[PRAAx] change p P (multiplicationMatrix F X m) (multiplicationMatrix F U m)
      (multiplicationMatrix F Y m) m l := by
  have a := product F X U Y m hm len hf hx hu hy h.andE₁
  have b := product F X Y U m hm len hf hx hy hu h.andE₂.andE₁
  unfold factor at a b
  unfold change factor TerminalWeightedOrbit.maps
  exact .andI a (.andI (trans (symm b) a) (power_rows p (scalar p l) F U m P hp hm len hf hu f h.andE₂.andE₂))

#print axioms power_rows
#print axioms of_restore

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
