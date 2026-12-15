import IPRADerivations.Algebra.FiniteSeries.ProjectCoordinates

/-! # A coefficient retraction after coordinate projection

The identity on a single coefficient implies the same identity for
every entry of a rectangular table and every truncated series. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearEdges (f : PTm 2) (p F I x A Λ r j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    inst2 f (scalarVector (Syn.shift p) (Syn.shift F) one
      (entry (entry (Syn.shift A) (var 0)) (Syn.shift j))) (Syn.shift x) ≐
    scalarVector (Syn.shift p) (Syn.shift I) one (entry (entry (Syn.shift Λ) (var 0)) (Syn.shift j)))
ipra_subst linearEdges [subst_inst2,subst_scalarVector,subst_entry,Syn.subst_shift,Syn.shift_subst]

def linearTable (f : PTm 2) (p F I x A Λ r d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶ linearEdges f (Syn.shift p) (Syn.shift F) (Syn.shift I)
    (Syn.shift x) (Syn.shift A) (Syn.shift Λ) (Syn.shift r) (var 0))
ipra_subst linearTable [subst_linearEdges,Syn.subst_shift,Syn.shift_subst]

def residueReturn (f g : PTm 2) (p F I x y : PTm n) :=
  Fm.all (inst2 g (scalarVector (Syn.shift p) (Syn.shift F) one
    (inst2 f (var 0) (Syn.shift x))) (Syn.shift y) ≐
      scalarVector (Syn.shift p) (Syn.shift I) one (var 0))
ipra_subst residueReturn [subst_inst2,subst_scalarVector,Syn.subst_shift,Syn.shift_subst]

theorem residue_return_at (f g : PTm 2) (p F I x y A : PTm n)
    (ret : Γ ⊢[PRAAx] residueReturn f g p F I x y) :
    Γ ⊢[PRAAx] inst2 g (scalarVector p F one (inst2 f A x)) y ≐ scalarVector p I one A := by
  ipra_elim ret at A using [residueReturn,subst_inst2,subst_scalarVector]

def extendRow (f : PTm 2) : PTm 2 :=
  jetMap f (fstT (var 1)) (sndT (var 1)) (var 0)

def extendTable (f : PTm 2) (d r x Λ : PTm n) :=
  jetMap (extendRow f) r (pairT d x) Λ
ipra_subst extendTable [subst_jetMap]

theorem extend_table_at (f : PTm 2) (d r x Λ i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry (entry (extendTable f d r x Λ) i) j ≐ inst2 f (entry (entry Λ i) j) x := by
  refine (entry_congr (jet_map_at (extendRow f) _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (jet_map_at f d x (entry Λ i) j hj)
  refine entry_congr ?_ (.eqRefl _)
  ipra_eval [extendRow,subst_jetMap]

theorem extend_linear_table (f g : PTm 2) (p F I x y Λ r d : PTm n)
    (ret : Γ ⊢[PRAAx] residueReturn f g p F I x y) :
    Γ ⊢[PRAAx] linearTable g p F I y (extendTable f d r x Λ) Λ r d := by
  unfold linearTable linearEdges
  ipra_enter [hj,hi] with [ret] using [subst_residueReturn,subst_extendTable,subst_inst2,
    subst_scalarVector,subst_entry]
  refine (congrInst2 g (scalar_coordinate_congr _ _ _
    (extend_table_at f _ _ _ _ _ _ hi hj)) (.eqRefl _)).eqTrans ?_
  exact residue_return_at f g _ _ _ _ _ _ ret

theorem return_extended_sum (f g : PTm 2) (p F I x y N A : PTm n)
    (ret : Γ ⊢[PRAAx] residueReturn f g p F I x y) :
    Γ ⊢[PRAAx] jetMap g N y (projectJet p F N (jetMap f N x A)) ≐ projectJet p I N A := by
  refine sequence_congr_bounded (jetMapBody g) (jetMapBody projectBody) _ _ _ ?_
  ipra_enter [hi] with [ret] using [subst_residueReturn,subst_projectJet,subst_jetMap]
  refine (jet_map_body g _ _ _).eqTrans (Prf.eqTrans ?_ (jet_map_body projectBody _ _ _).eqSymm)
  refine (congrInst2 g ((project_jet_at _ _ _ _ _ hi).eqTrans
    (scalar_coordinate_congr _ _ _ (jet_map_at f _ _ _ _ hi))) (.eqRefl _)).eqTrans ?_
  exact (residue_return_at f g _ _ _ _ _ _ ret).eqTrans (project_body _ _ _).eqSymm

#print axioms residue_return_at
#print axioms extend_table_at
#print axioms extend_linear_table
#print axioms return_extended_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
