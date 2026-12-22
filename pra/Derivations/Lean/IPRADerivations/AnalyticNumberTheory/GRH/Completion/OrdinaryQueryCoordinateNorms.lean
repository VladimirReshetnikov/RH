import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCompletedNorms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantCoordinateRow

/-! # The ordinary queries with a computed local price

The weighted sum uses a single program depending on the metric and
the short block. Full rank of the rows and all local inequalities
follow from the coordinate choice. The short block, its size and
rank, and the global estimates on this sum remain inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (identityMat)
open RHEndpointUnit (cutoff)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalDeterminantProduct (coordinateRow coordinate_menu)

def coordinateNorms (y : PTm 1) : Prop :=
  completionTest y fun H V m h r _ z _ U => U = coordinateRow z H V m h r

theorem completed_of_coordinate_norms (y : PTm 1) (bound : coordinateNorms y) :
    completedNorms y := by
  intro M x gen dom guard
  obtain ⟨B,H,V,h,r,v,a₁,d₁,a₂,d₂,α,β,arch,pos,rep,fit,sym,piv,short,
    cap,diag,left,right,total,U,a,b,g,price,rest⟩ := bound M x gen dom guard
  subst U
  refine ⟨B,H,V,h,r,v,a₁,d₁,a₂,d₂,α,β,arch,pos,rep,fit,sym,piv,short,
    cap,diag,left,right,total,_,a,b,g,?_,rest⟩
  intro p _ hp
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hp (prepend sym (prepend piv (prepend short nil)))
  let q := (ordinary y).actual cutoff y
  let z := principalData q q.tailOrder B
  let m := h*v
  have row := coordinate_menu z p H V m h r (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3)
  exact ⟨identityMat m,m,close (maximal M x) ctx row.andE₁,
    close (maximal M x) ctx row.andE₂.andE₁,close (maximal M x) ctx row.andE₂.andE₂⟩

theorem rh_of_coordinate_norms_at_cutoff (h : coordinateNorms cutoff) : RHDerivable :=
  rh_of_completed_norms_at_cutoff (completed_of_coordinate_norms _ h)

theorem rh_of_coordinate_norms (first : coordinateNorms cutoff)
    (_second : coordinateNorms (two*cutoff)) :
    RHDerivable := rh_of_coordinate_norms_at_cutoff first

#print axioms completed_of_coordinate_norms
#print axioms rh_of_coordinate_norms_at_cutoff
#print axioms rh_of_coordinate_norms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
