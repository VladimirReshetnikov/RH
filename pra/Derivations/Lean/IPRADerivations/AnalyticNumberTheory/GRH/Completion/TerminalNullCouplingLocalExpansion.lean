import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLocalSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistedRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRawComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingParameterPrimitive

/-! Descend an untwisted coefficient identity in a monic quotient without choosing a special basis. -/

set_option autoImplicit false
set_option maxHeartbeats 2350000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

/-- The original coefficient comparison. It only uses the parameter X
and the integral data stored in the plan. Neither the twist nor the
rounded scalars are part of this hypothesis. -/
def localExpansion (Ω : Set (Fm PTm 1)) (s : SourcePlan) (b D d F R S X : PTm 1) (G : PTm 2) : Prop :=
  ∀ j : PTm 1, degreeWord d (volume a.Q b a.m) j d ∈ Ω →
    localEquality a.p d F R S (inst2 G j (var 0))
      (s.rawVector a b d j F (s.numerators a.p D d F R S X)) ∈ Ω

theorem finite_of_local_pos (g : Generated M x) (s : SourcePlan) (b D d F R S X U V : PTm 1)
    (G : PTm 2) (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (hd : le one d ∈ theory M x) (hF : le one F ∈ theory M x)
    (hR : lt R (pw (pw a.p (d+d)) F) ∈ theory M x)
    (root : (monicPower (pw a.p (d+d)) F R S X D ≐ scalarVector (pw a.p (d+d)) F a.p U) ∈ theory M x)
    (inv : (monicMul (pw a.p (d+d)) F R S U V ≐ unit (monicPacket (pw a.p (d+d)) F R S)) ∈ theory M x)
    (ok : s.natural.fits a b d ∈ theory M x)
    (rows : localExpansion a (theory M x) s b D d F R S X G) :
    finiteSource a (theory M x) b D d G := by
  let q := pw a.p (d+d)
  let T := monicPower q F R S X (twistHeight D)
  let Z := s.numerators a.p D d F R S X
  have nil : Uses (theory M x) [] := by simp [Uses]
  have algebra := prepend hF (prepend hR (prepend root (prepend inv (prepend ok nil))))
  have ctx := prepend hp (prepend hD (prepend hd algebra))
  have hq := close (maximal M x) ctx (double_precision a.p d (item ctx 0) (item ctx 2)).andE₁
  refine finite_of_raw a g (s.residualPlan a.p D d F R S X U) b D d F T
    (SourcePlan.leftProduct q F R S T Z) G hp hD ?_ ?_ ?_ ?_
  · exact close (maximal M x) ctx (parameter_primitive a.p d F R S D X U V
      (item ctx 0) (item ctx 2) (item ctx 3) (item ctx 4) (item ctx 1) (item ctx 5) (item ctx 6))
  · exact close (maximal M x) ctx
      (s.residual_fits a b D d F R S X U (item ctx 0) (item ctx 7))
  · have c := prepend hq ctx
    exact close (maximal M x) c (s.numerator_split a.p D d F R S X U
      (item c 0) (item c 4) (item c 5) (item c 2) (item c 6))
  · intro j l w hl
    have c := prepend (rows j w) (prepend hl (prepend hq ctx))
    exact close (maximal M x) c (s.twisted_row a b d j F R S X (twistHeight D) l Z G
      (item c 3) (item c 2) (item c 6) (item c 7) (item c 1) (item c 0))

#print axioms finite_of_local_pos

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
