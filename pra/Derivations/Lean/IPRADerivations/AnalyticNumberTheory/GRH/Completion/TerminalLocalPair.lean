import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalDenominator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossPair

/-! The local certificate for the exact pair of polynomial tables.
At primes outside the original coefficient denominators only a
strictly negative signed cap can require a local check. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 5700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeProductHeight (signedCap)
open TerminalCrossGram (gram subst_gram)
open TerminalCrossScalar (scalar shaped)
open TerminalLocalBasis (field test)
open TerminalLocalCoefficient (coefficients)
open TerminalLocalCompanion (rows)
open TerminalLocalDenominator (total outside)
open TerminalLocalGram (matrix gram_integral)

namespace TerminalLocalPair

variable {n : ℕ} {Γ : List (Fm PTm n)}

def element (F m P Q h k d : PTm n) := scalar F m (gram P Q d h k) k (d+d)

def exception (p F m P Q h k d : PTm n) (e : ZT n) :=
  dvd p (total F m P Q h k d) ⋎ lt e.pos e.neg

def condition (p F m P Q h k d S : PTm n) (e : ZT n) :=
  exception p F m P Q h k d e ⟶ test p F (element F m P Q h k d) m S e

def checks (F m P Q h k d T C S : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift C) ⟶ prime (var 0) ⟶ condition (var 0)
    (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift Q) (Syn.shift h) (Syn.shift k)
    (Syn.shift d) (Syn.shift S) (signedCap (Syn.shift T) (var 0)))

ipra_subst TerminalCrossScalar.scalar [TerminalCrossScalar.subst_rows,TerminalCrossScalar.subst_data,
  RationalPolynomialMonicHornerReductionGaussianEmbedding.subst_remainder]
ipra_subst element [subst_scalar,subst_gram]

theorem neutral (p F m P Q h k d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (f : Γ ⊢[PRAAx] coefficients p F m) (left : Γ ⊢[PRAAx] matrix p P h k d)
    (right : Γ ⊢[PRAAx] matrix p Q h k d) :
    Γ ⊢[PRAAx] rows p (element F m P Q h k d) m := by
  have entries := gram_integral _ _ _ _ _ _ hp left right
  have determinant := TerminalLocalDeterminant.output _ _ _ _ hp entries
  exact TerminalLocalReduction.output _ _ _ _ _ hp hm (shaped _ _) (shaped _ _)
    (field _ _ _ f) (field _ _ _ determinant)

theorem at_prime (p F m P Q h k d S : PTm n) (e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (tests : Γ ⊢[PRAAx] condition p F m P Q h k d S e) :
    Γ ⊢[PRAAx] test p F (element F m P Q h k d) m S e := by
  ipra_cases (lt_or_le e.pos e.neg) as [negative,nonnegative] with [hp,hm,tests]
  · exact tests.impE (.orI₂ negative)
  ipra_by_cases bad : dvd p (total F m P Q h k d) with *
  · exact tests.impE (.orI₁ bad)
  have inputs := outside p F m P Q h k d hp bad
  have output := neutral _ _ _ _ _ _ _ _ hp hm inputs.andE₁ inputs.andE₂.andE₁ inputs.andE₂.andE₂
  exact .andI inputs.andE₁ (.orI₁ (.andI nonnegative output))

theorem on_basis (F m P Q h k d T C S : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (tests : Γ ⊢[PRAAx] checks F m P Q h k d T C S) :
    Γ ⊢[PRAAx] TerminalLocalBasis.checks F (element F m P Q h k d) m T C S := by
  unfold TerminalLocalBasis.checks
  ipra_enter [hi,hp] with [hm] using [subst_element]
  exact at_prime _ _ _ _ _ _ _ _ _ _ hp hm ((tests.allOpen.wk.wk.impE hi).impE hp)

#print axioms on_basis

end TerminalLocalPair

namespace TerminalCrossPair.Data

variable {Γ : List (Fm PTm 1)} (a : Data)

def badDenominator := total a.F a.degree a.P a.Q a.h a.k a.d

def localChecks (r : PTm 1) (b : ZT 1) :=
  let z := a.model.norm.ceiling r b
  TerminalLocalPair.checks a.F a.degree a.P a.Q a.h a.k a.d z.caps z.cutoff z.power

theorem places (r : PTm 1) (b : ZT 1)
    (guards : Γ ⊢[PRAAx] (a.model.norm.ceiling r b).guards)
    (nz : Γ ⊢[PRAAx] (a.model.norm.ceiling r b).nonzero)
    (checks : Γ ⊢[PRAAx] a.localChecks r b) :
    Γ ⊢[PRAAx] (a.model.norm.ceiling r b).places :=
  a.model.places_on_basis r b guards nz
    (TerminalLocalPair.on_basis _ _ _ _ _ _ _ _ _ _ guards.andE₁ checks)

#print axioms places

end TerminalCrossPair.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
