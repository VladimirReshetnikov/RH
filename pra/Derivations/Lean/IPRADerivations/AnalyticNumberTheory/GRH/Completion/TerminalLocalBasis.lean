import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalRemainder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossCertificate

/-! Finite-place certificates for the same monic polynomial and
determinant as the archimedean calculation. Nonnegative allowances
can use the original coefficients without taking a power. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalMonicReduction (singleton_lookup)
open Primes (prime)
open RationalMonicScalarNorm (norm subst_norm)
open RationalPrimeProductHeight (signedBounds signedCap)
open RationalPrimeValuation (nonzero value ratio subst_nonzero)
open TerminalCrossScalar (row_at shaped ready)
open TerminalLocalCoefficient (coefficients transfer get subst_coefficients)
open TerminalLocalCompanion (rows)
open TerminalLocalRemainder (iterate)
open TerminalLocalStandard (integral_norm)

namespace TerminalLocalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}

def test (p F G m S : PTm n) (e : ZT n) :=
  coefficients p F m ⋏ ((le e.neg e.pos ⋏ rows p G m) ⋎
    rows p (iterate (TerminalCrossScalar.rows F m) G m (ratio p e.pos e.neg) S) m)

def checks (F G m T C S : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift C) ⟶ prime (var 0) ⟶
    test (var 0) (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift S)
      (signedCap (Syn.shift T) (var 0)))

theorem field (p F m : PTm n) (h : Γ ⊢[PRAAx] coefficients p F m) :
    Γ ⊢[PRAAx] rows p (TerminalCrossScalar.rows F m) m := by
  unfold rows
  ipra_enter [hi] with [h] using [subst_coefficients]
  ipra_scope i sh Δ shifting [F,m]
  exact transfer _ ((entry_congr (row_at F' m' i hi) (.eqRefl zero)).eqTrans (singleton_lookup _))
    (get _ _ _ _ h hi)

theorem bound (p F G m S : PTm n) (e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm (TerminalCrossScalar.rows F m) G m))
    (h : Γ ⊢[PRAAx] test p F G m S e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (norm (TerminalCrossScalar.rows F m) G m))) (ZT.ofNat m*e) := by
  have f := field _ _ _ h.andE₁
  ipra_cases h.andE₂ as [ordinary,powered] with [hp,hm,hG,hn,f]
  · exact TerminalLocalPlaces.of_integral _ _ _ _ _ hp
      (integral_norm _ _ _ _ hp hm (shaped _ _) hG f ordinary.andE₂) ordinary.andE₁
  · exact TerminalLocalRemainder.sound _ _ _ _ _ _ hp hm (sequence_length _ _ _) (shaped _ _) hG hn f powered

theorem signed (F G m T C S : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm (TerminalCrossScalar.rows F m) G m))
    (h : Γ ⊢[PRAAx] checks F G m T C S) :
    Γ ⊢[PRAAx] signedBounds T C (norm (TerminalCrossScalar.rows F m) G m) S m := by
  unfold signedBounds
  ipra_enter [hi,hp] with [hm,hG,hn] using [subst_rowShape,subst_nonzero,subst_norm,TerminalCrossScalar.subst_rows]
  have row := (h.allOpen.wk.wk.impE hi).impE hp
  simpa only [Syn.shift,subst_norm,TerminalCrossScalar.subst_rows] using bound _ _ _ _ _ _ hp hm hG hn row

#print axioms signed

end TerminalLocalBasis

namespace TerminalCrossCertificate.Model

variable {Γ : List (Fm PTm 1)} (a : Model)

def basisChecks (r : PTm 1) (b : ZT 1) :=
  let z := a.norm.ceiling r b
  TerminalLocalBasis.checks a.F z.G z.degree z.caps z.cutoff z.power

theorem places_on_basis (r : PTm 1) (b : ZT 1)
    (guards : Γ ⊢[PRAAx] (a.norm.ceiling r b).guards)
    (nz : Γ ⊢[PRAAx] (a.norm.ceiling r b).nonzero)
    (checks : Γ ⊢[PRAAx] a.basisChecks r b) :
    Γ ⊢[PRAAx] (a.norm.ceiling r b).places :=
  TerminalLocalBasis.signed _ _ _ _ _ _ guards.andE₁
    (ready a.F a.degree a.A a.k a.d guards.andE₁).andE₂.andE₂ nz checks

#print axioms places_on_basis

end TerminalCrossCertificate.Model
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
