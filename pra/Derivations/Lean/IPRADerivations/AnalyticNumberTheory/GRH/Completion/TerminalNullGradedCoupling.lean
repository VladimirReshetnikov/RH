import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayNetwork

/-! Extract a factor of grade W I in every coordinate of a
prime-power coupling on the actual replay tables. The same grade
shift and the same divisor p^k work simultaneously at every index. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (totalDegree)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gradedEquations (p W D I a z : PTm n) :=
  (a + (W*D) * gradedFactor W I a ≐ W*I + gradedShift W D I a) ⋏
    z ≐ pw p (gradedFactor W I a) * gradedScalar p W I a z
ipra_subst gradedEquations

theorem graded_at (p F W D I a X l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le I D)
    (paid : Γ ⊢[PRAAx] multiple p F X ⋎ le (W*I) a) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] gradedEquations p W D I a (entry X l) := by
  refine .andI (graded_shift _ _ _ _ hI) (graded_scalar _ _ _ _ _ hp ?_)
  ipra_cases paid as [div,bound] with [hl]
  · exact .orI₁ (multiple_at_entry _ _ _ _ div hl)
  · exact .orI₂ bound

theorem table_coefficient_grade (p F S H m J N U M K A B E r Q s a h h' C j b D I l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hI : Γ ⊢[PRAAx] le I D)
    (perm : Γ ⊢[PRAAx] routes A B Q r) (limited : Γ ⊢[PRAAx] boundedEdges E J r)
    (hs : Γ ⊢[PRAAx] lt s Q) (ha : Γ ⊢[PRAAx] lt a r)
    (hh : Γ ⊢[PRAAx] le h N) (hh' : Γ ⊢[PRAAx] le h' N)
    (degree : Γ ⊢[PRAAx] totalDegree C h ≐ pw p (entry E a))
    (hj : Γ ⊢[PRAAx] lt j h') (hl : Γ ⊢[PRAAx] lt l F) :
    let t := entry (entry A a) s
    let x := siteAt U M K A B E r s
    let y := siteAt U M K A B E r t
    let V := replayTable p F S H m J U M K A B E N r
    let X := couplingCoefficient p F S H C (entry (V s) h) (entry (V t) h') h j m
    let g := x.couplingGrade y p F S m J N h h' C j b D I
    Γ ⊢[PRAAx] gradedEquations p (pw p J) D I g (entry X l) := by
  intro t x y V X g
  have test := table_coefficient_price p F S H m J N U M K A B E r Q s a h h' C j b (pw p J)
    hp hF perm limited hs ha hh hh' (le_refl _) degree hj
  refine graded_at p F (pw p J) D I g X l hp hI ?_ hl
  ipra_cases test as [div,pay] with [hI]
  · exact .orI₁ div
  · exact .orI₂ (x.coupling_grade_bound y p F S m J N h h' C j b D I hI pay)

#print axioms graded_at
#print axioms table_coefficient_grade

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
