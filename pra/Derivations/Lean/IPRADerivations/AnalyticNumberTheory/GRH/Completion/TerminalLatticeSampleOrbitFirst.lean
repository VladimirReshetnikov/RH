import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitLinks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairTranslate

/-! With a single translate and a single source slot, every chosen primary
column reads the same original packet value, independently of the pivot history.
The reflection controls which column is chosen but never multiplies its value. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open NearRowsCofinal (cutoffCoordinate)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowElimination (shape)
open SpreadInducedAction (coisometry)
open SpreadColumnBasis (ambient lifted_primary primary_column classes_project search_of_entry
  rank_of_coisometry boundary position)
open SpreadTranslateStack (stack width)
open SpreadTranslateTuple (labels)
open SpreadTranslatedTable (translate subst_translate)
open SpreadGreedySequence (history)
open SpreadGreedyStack (fields score)
open TerminalSourceFamilyTable (familyAt tableSize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem first_translate (T : PTm 3) (σ : PTm 1) (q : PTm 2) (K h d s x y t j : PTm n)
    (e : Γ ⊢[PRAAx] inst1 σ x ≐ y) (small : Γ ⊢[PRAAx] le s d)
    (single : Γ ⊢[PRAAx] s ≐ one) (only : Γ ⊢[PRAAx] fstT x ≐ zero)
    (ht : Γ ⊢[PRAAx] lt t h) (hj : Γ ⊢[PRAAx] lt j (width (history q K x) s)) :
    let b := history q K x
    Γ ⊢[PRAAx] cell (stack (ambient σ T) b h s x) t j ≐ cell (translate T h d zero y) t zero := by
  intro b
  have hs := Common.pos_of_one_le (OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) hj))
  have hk := Division.quo_lt_of_lt_mul hs (lt_congr (.eqRefl j) (mul_comm (length (SpreadTranslateTuple.labels b)) s) hj)
  have zeroLabel := le_antisymm (le_congr (.eqRefl _) only ((history_bound q K x _).impE hk)) (zero_le _)
  have zeroSlot := le_antisymm (Order.le_of_lt_succ
    (lt_congr (.eqRefl _) single (div_mod_at (x := j) hs).andE₂)) (zero_le _)
  refine (history_cell T σ _ _ _ _ _ _ _ _ e small ht hj).eqTrans ?_
  ipra_rw [zeroLabel,zeroSlot] using [subst_translate,subst_cell]

variable {Δ : List (Fm PTm 1)} {s : Inputs} {t : PTm 1} (p : OrbitSample s t)

theorem first_coordinate
    (hc : Δ ⊢[PRAAx] lt p.l (tableSize p.S))
    (ht : Δ ⊢[PRAAx] le one (length (familyAt p.S p.q p.l)))
    (sq : Δ ⊢[PRAAx] shape p.Q p.a.columns p.R)
    (iso : Δ ⊢[PRAAx] coisometry p.Q p.a.columns p.R)
    (hv : Δ ⊢[PRAAx] le one p.a.columns) (hR : Δ ⊢[PRAAx] le one p.R)
    (hr : Δ ⊢[PRAAx] le one p.r)
    (single : Δ ⊢[PRAAx] p.m ≐ one) (only : Δ ⊢[PRAAx] p.j₀ ≐ zero) :
    Δ ⊢[PRAAx] cell (coordinateTable p.data p.L p.r p.u p.i) zero zero ≐
      cell (translate p.ambientPacket p.R p.d zero p.inner) zero zero := by
  have full := classes_project p.diagram p.deg p.a.classes p.Q p.a.columns (search_of_entry _ _ _ hc ht)
    hv sq (rank_of_coisometry _ _ _ sq iso)
  have sizes := fields (Γ := Δ) p.j₀ p.d p.a.columns p.m p.request
  have y := sizes.andE₂.andE₂
  have first := lt_congr (.eqRefl zero) (boundary s cutoffCoordinate t p.M p.T p.a.columns p.m p.y
    y.andE₁ y.andE₂) hr
  let w := width p.labels p.m
  let F := stack (ambient backReader p.P) p.labels p.a.classes p.m p.y
  have idx := primary_column p.Y p.projected p.a.columns w p.w zero full first
  have addr := lifted_primary p.Y p.projected F p.Z p.a.classes p.a.columns w p.w _ zero full
    (class_lt hR) first
  have origin := primary_address p.W (p.J p.P) p.a.degree p.i p.a.classes p.K p.a.columns
    p.a.group p.a.support p.r zero zero _ hR hv hr addr
  have other := primary_address p.W F p.a.degree p.i p.a.classes p.K w
    p.a.group p.a.support w zero _ _ hR idx idx (.eqRefl _)
  have key := front_at (Γ := Δ) p.j₀ p.d p.R p.m p.key p.payload
  have back := back_at (Γ := Δ) p.j₀ p.d p.a.columns p.m p.Q p.inner
  have tr := translated_at p.P frontReader backReader p.W p.a.degree p.i p.K p.a.group p.a.support
    p.y p.inner p.a.classes p.labels p.m zero _ key back hR idx
  have small := mul_le_mul_left p.c (pw_le_pw p.f (le_succ_self p.z) (Γ := Δ))
  exact origin.eqTrans (other.eqSymm.eqTrans (tr.eqTrans
    (first_translate p.ambientPacket backReader (score p.T)
      (SpreadGreedyScalar.translates s cutoffCoordinate t p.M p.a.columns p.m)
      p.R p.d p.m p.y p.inner zero _ back small single (sizes.andE₁.eqTrans only) hR idx)))

#print axioms first_translate
#print axioms first_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
