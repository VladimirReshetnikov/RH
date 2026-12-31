import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoefficientTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedPaths
import IPRADerivations.Foundations.TableEntries

/-! # The paths in a packet from a single translated response

For each translate the response is a rectangular array, indexed
first by the support and then by the original coordinates. The
filling matrix acts on the transpose of its image at the label. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.Table (table table_ext sameCells sameList cell subst_cell)
open TerminalFillingValueRows (valueRows subst_valueRows)
open TerminalGeneratorProjection (target subst_target)
open TerminalRestrictedPaths (paths values value_at subst_values)
open TerminalThetaPolynomial (response subst_response)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U R t h j u k : PTm n}

def transposeBody : PTm 3 :=
  let a := var 2
  target (cell (fstT a) (var 1) (var 0)) (fstT (sndT a)) (sndT (sndT a))

def observations (R m i N X : PTm n) :=
  table transposeBody N X (pairT R (pairT m i))

def filledResponse (F R m i b N X : PTm n) :=
  valueRows F (observations R m i N X) b N X

ipra_subst observations
ipra_subst filledResponse [subst_valueRows,subst_observations]

theorem observation_at (R m i N X l a : PTm n)
    (hl : Γ ⊢[PRAAx] lt l N) (ha : Γ ⊢[PRAAx] lt a X) :
    Γ ⊢[PRAAx] cell (observations R m i N X) l a ≐ target (cell R a l) m i := by
  ipra_table hl ha [transposeBody,subst_target,subst_cell]

theorem path_values (m i N X : PTm n) (e : Γ ⊢[PRAAx] response U t ≐ R) :
    Γ ⊢[PRAAx] values U m i N X t ≐ observations R m i N X := by
  apply table_ext
  unfold sameCells sameList
  ipra_enter [hl,ha] with [e] using [subst_response,subst_entry]
  ipra_scope [l,a] sh Δ shifting [U,m,i,N,X,t,R]
  refine (value_at U' m' i' N' X' t' l a hl ha).eqTrans ?_
  ipra_rw [e] using [subst_target,subst_cell]
  exact (observation_at R' m' i' N' X' l a hl ha).eqSymm

theorem path_of_response (F m i b N X : PTm n) (e : Γ ⊢[PRAAx] response U t ≐ R) :
    Γ ⊢[PRAAx] paths F U m i b N X t ≐ filledResponse F R m i b N X := by
  unfold paths filledResponse
  ipra_rw [path_values m i N X e] using [subst_valueRows]

theorem packet_path (c : PTm 2) (F R S m i b N G X w r t : PTm n)
    (hh : Γ ⊢[PRAAx] lt h u) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] paths F (cell (packets c R S m G w u k r) h j) m i b N X t ≐
      filledResponse F (entry (cell R h j) t) m i b N X := by
  apply path_of_response
  exact entry_congr ((congrFst (packets_at c R S m G w r hh hj)).eqTrans
    (fst_pair _ _)) (.eqRefl _)

#print axioms observation_at
#print axioms path_values
#print axioms path_of_response
#print axioms packet_path

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn
