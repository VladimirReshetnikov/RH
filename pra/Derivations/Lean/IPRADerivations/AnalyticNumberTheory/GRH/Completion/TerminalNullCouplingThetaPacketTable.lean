import IPRADerivations.Algebra.FiniteSeries.ProjectedTable
import IPRADerivations.Algebra.FiniteSeries.QuadraticFrobenius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReducedProducts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaResidueEmbedding

/-! # Lift the univariate test from a parameter packet

The source test uses the truncated algebra of width D. After
lifting, the same test holds for the image of the leading
coefficient and the unit of the full residue algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem packet_table (u f : PTm 2) (q p D R S U V F P T t d v x C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D D R S U V)
    (hF : Γ ⊢[PRAAx] le one F) (hP : Γ ⊢[PRAAx] lt P (pw q F))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q F P T x)
    (scal : Γ ⊢[PRAAx] homNatScale f q D q F x)
    (table : Γ ⊢[PRAAx] projectedTable u p D d v
      (inertSeries p D zero zero d C (unit (monicPacket p D zero zero)))) :
    let r := residueRelation q p F P
    let g := coeffChain f projectBody
    let y := pairT x (pairT p F)
    Γ ⊢[PRAAx] projectedTable (coeffChain u f) p F d (pairT v x)
      (inertSeries p F r t d (inst2 g C y) (unit (monicPacket p F r t))) := by
  intro r g y
  have data := residue_embedding f q p D R S U V F P T t x hp packet hF hP hom scal
  have out := projected_table_chain u f p D F d v x _ table data.andE₂
  have eq := map_inert_series g p D zero zero F r t y d C (unit (monicPacket p D zero zero)) data.andE₁
  have h1 : Γ ⊢[PRAAx] inst2 g (unit (monicPacket p D zero zero)) y ≐ unit (monicPacket p F r t) :=
    data.andE₁.andE₂.andE₁
  ipra_rw [eq,h1] at out using [subst_projectedTable,subst_inertSeries]
  exact out

#print axioms packet_table

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
