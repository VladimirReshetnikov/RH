import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLocalExpansion

/-! At degree zero only integrality is needed, and all the unknown scalars can be set to zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume degreeWord)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply multiply_guard subst_multiply)


open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelNumerals (Generated)
open HeckeColengthResidueSums (scalarVector)
open RationalAlgebra (multiply_congr)
open GaussianRationalSyntheticBounds (natCode_congr)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem constant_residue (p d F R S y W z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] d ≐ zero) (e : Γ ⊢[PRAAx] localEquality p d F R S y W) :
    Γ ⊢[PRAAx] residueEquation p d (multiply (natCode (pw p d)) y) z := by
  have q := (congrAp2 powF hd (.eqRefl p)).eqTrans (pw_zero p)
  have eq := (congrAp2 powF ((congrAdd (.eqRefl d) hd).eqTrans (add_zero d)) (.eqRefl p))
  refine .andI (integral_congr _ (multiply_congr (natCode_congr eq.eqSymm) (.eqRefl _)) e.andE₁) ?_
  have vanish (x : PTm n) : Γ ⊢[PRAAx] rem x (pw p d) ≐ zero :=
    (congrAp2 remF (.eqRefl x) q).eqTrans (Euler.rem_one x)
  exact (vanish z).eqTrans ((vanish _).eqSymm.eqTrans (Division.div_mod_of_lt
    (Common.pos_pw (Common.pos_of_two_le hp.andE₁) d) (scalar_residue_lt p d _ hp)).andE₂)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem finite_of_local_zero (s : SourcePlan) (b D d F R S X : PTm 1)
    (G : PTm 2) (hp : prime a.p ∈ theory M x) (hd : (d ≐ zero) ∈ theory M x)
    (ok : s.natural.fits a b d ∈ theory M x)
    (rows : localExpansion a (theory M x) s b D d F R S X G) :
    finiteSource a (theory M x) b D d G := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hp (prepend hd (prepend ok nil))
  refine ⟨s.scale a.p d zero,
    close (maximal M x) ctx (s.scale_fits a b d zero (item ctx 0) (item ctx 2)),
    close (maximal M x) ctx (s.scale_small a d zero (item ctx 0)),?_⟩
  intro j w
  have t := prepend (rows j w) ctx
  exact close (maximal M x) t
    (constant_residue a.p d F R S (inst2 G j (var 0)) _ _ (item t 1) (item t 2) (item t 0))

#print axioms constant_residue
#print axioms finite_of_local_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
