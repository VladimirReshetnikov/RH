import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitPhaseEntry

/-! Read the scalar orbit using the computed support lookup
and trace pairing. Each scalar trace is checked separately.
Neither an exponent program nor a sum formula for each group
element is an input to this criterion. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalFiniteSum (sum subst_sum)
open SpreadClassMass (sampleAt subst_sampleAt readPhase subst_readPhase torusSum subst_torusSum
  unitPhase subst_unitPhase supported unsupported selection)
open SpreadClassMass.Lines (phaseTrace)
open SpreadDualVolume (dimension upper support subst_dimension subst_upper subst_support)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Phase

def row (Y R Z : PTm 2) (p r k s d i : PTm n) :=
  let N := dimension r k
  let w := input p N s (normalizedInput p r k s)
  let a := inst2 (reverseIndex blockDigits blockReader) i w
  let u := inst2 (formCode blockDigits) a (normalizedInput p r k s)
  check Y R Z (survivors p N s) p (parameters p N s) (pairT d w) i u a (pw p (upper r k*s))

def tests (Y R Z : PTm 2) (p r k s d : PTm n) :=
  let N := dimension r k
  let G := survivors p N s
  let y := pairT d (input p N s (normalizedInput p r k s))
  selection R (pred p) G (SpreadClassMass.args G (parameters p N s) y) y ⋏ tableLaw Z p y ⋏
    Fm.all (lt (var 0) (Syn.shift G) ⟶ row Y R Z (Syn.shift p) (Syn.shift r)
      (Syn.shift k) (Syn.shift s) (Syn.shift d) (var 0))

ipra_subst row [pw,subst_ap2]

theorem phase_at (Y R Z : PTm 2) (p r k s d i : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p) :
    let N := dimension r k
    let G := survivors p N s
    let y := pairT d (input p N s (normalizedInput p r k s))
    (Γ ⊢[PRAAx] tableLaw Z p y) →
    (Γ ⊢[PRAAx] row Y R Z p r k s d i) →
    (Γ ⊢[PRAAx] readPhase p (inst2 residue i y) (torusSum Y conjugate R G p (parameters p N s) y i)
      (inst2 normalizedPhase i y)) := by
  intro N G y law h
  let m := upper r k*s
  let B := chainForm p r k s
  let t := blockParams r k s
  let w := input p N s (normalizedInput p r k s)
  let a := inst2 (reverseIndex blockDigits blockReader) i w
  have hu := lt_congr (form_code blockDigits p N s m B t a).eqSymm (.eqRefl p)
    (pair_lt _ _ _ _ _ pr.andE₁)
  have e := extension_at (Γ := Γ) blockDigits blockReader p N s m B t d i
  ipra_rw [residue_at p N s (normalizedInput p r k s) d i,e] using [subst_readPhase]
  exact read_check Y R Z G p _ y _ _ _ _ pr hu law h

theorem trace (Y R Z : PTm 2) (p r k s d : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] tests Y R Z p r k s d) :
    let N := dimension r k
    let G := survivors p N s
    let y := pairT d (input p N s (normalizedInput p r k s))
    Γ ⊢[PRAAx] phaseTrace Y normalizedPhase conjugate R residue G G p (parameters p N s) y := by
  have law := h.andE₂.andE₁
  have rows := h.andE₂.andE₂
  dsimp only [phaseTrace]
  refine .andI h.andE₁ ?_
  ipra_enter [hi] with [pr,law] using [Fermat.subst_prime,subst_tableLaw,subst_readPhase,subst_torusSum,
    subst_input,subst_normalizedInput,subst_dimension,subst_parameters,subst_survivors]
  have a := rows.allOpen
  simp only [Syn.shift,subst_survivors,subst_dimension] at a
  exact phase_at _ _ _ _ _ _ _ _ _ pr law (a.wk.impE hi)

#print axioms phase_at
#print axioms trace

end Phase

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
