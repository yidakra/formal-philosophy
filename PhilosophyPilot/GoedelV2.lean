import PhilosophyPilot.Scott

/-!
# Gödel's argument with modified essence (variant 2): `UniqueEss2` fails in S5

Source: `Notes.GoedelVariantHOML2` (actualist; Figure 7 of [J75]),
`Notes.GoedelVariantHOML2AndersonQuant` (mixed) and `Notes.GoedelVariantHOML2poss`
(possibilist; Figure 17), arXiv:2609.26806v3, ancillary files. All three are S5 theories with
the axioms `Ax1`, `Ax2a`, `Ax2b`, `Ax3`, `Ax4` and `Ax1Gen`; they prove `UniqueEss1` and record
a Nitpick countermodel to `UniqueEss2 : ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ ≡ᵐ ψ)⌋` as an anonymous
`example` closed by `sorry`.

The three copies differ only in the quantifier over individuals inside necessary property
inclusion (`PInc`, hence `Ess`), inside `ConjOfPropsFrom` (hence `Ax1Gen`) and inside necessary
existence `E`:

| version        | `PInc`, `ConjOfPropsFrom` | `E`  |
|----------------|---------------------------|------|
| `GoedelV2`     | actualist `∀ᴱ`            | `∃ᴱ` |
| `GoedelV2AQ`   | possibilist `∀ᵐ`          | `∃ᴱ` |
| `GoedelV2Poss` | possibilist `∀ᵐ`          | `∃ᵐ` |

They are separate theory versions, each in its own namespace. Each is refuted on the S5 frame
`Scott.idWorlds` (two worlds, each seeing only itself, one individual actual at both), with
"positive" read as "had by the individual at this world". `UniqueEss2` does not mention
positivity, so the refutation is of the frame; the axioms are checked to hold there, which also
shows they are jointly satisfiable over S5.
-/

namespace PhilosophyPilot

open PhilosophyPilot.HOML
open PhilosophyPilot.Scott (idWorlds idWorldsP idWorlds_nonempty idWorlds_S5)

/-- "Being anything" and "being at w₀" differ (at w₁) on `Scott.idWorlds`. -/
private theorem idWorlds_two_props_differ :
    (fun _ _ => True : idWorlds.Property) ≠ (fun _ v => v = false) := fun h => by
  have h₁ : True = (true = false) := congrFun (congrFun h ()) true
  exact Bool.noConfusion (cast h₁ trivial)

/-! ## Actualist: `Notes.GoedelVariantHOML2` -/

namespace GoedelV2

variable {F : Frame} (P : F.Property → F.Prop')

/-- God-like (upstream `G x := ∀ᵐ φ, P φ →ᵐ φ x`). -/
def G (x : F.Entity) : F.Prop' := mallposs fun φ : F.Property => mimp (P φ) (φ x)

/-- Necessary property inclusion (upstream `PInc φ ψ := □(∀ᴱ y, φ y →ᵐ ψ y)`, `⊃ᴺ`). -/
def PInc (φ ψ : F.Property) : F.Prop' := mbox (mallact fun y => mimp (φ y) (ψ y))

/-- Essence, modified so that `φ` must be exemplified by `x` (upstream `Ess`). -/
def Ess (φ : F.Property) (x : F.Entity) : F.Prop' :=
  mand (φ x) (mallposs fun ψ : F.Property => mimp (ψ x) (PInc φ ψ))

/-- Necessary existence (upstream `E x := ∀ᵐ φ, Ess φ x →ᵐ □(∃ᴱ x, φ x)`). -/
def E (x : F.Entity) : F.Prop' :=
  mallposs fun φ : F.Property => mimp (Ess φ x) (mbox (mexiact fun x => φ x))

/-- Upstream `PosProps Φ := ∀ᵐ φ, Φ φ →ᵐ P φ`. -/
def PosProps (Φ : F.Property → F.Prop') : F.Prop' := mallposs fun φ => mimp (Φ φ) (P φ)

/-- Upstream `ConjOfPropsFrom φ Φ := □(∀ᴱ z, φ z ↔ᵐ (∀ᵐ ψ, Φ ψ →ᵐ ψ z))`. -/
def ConjOfPropsFrom (φ : F.Property) (Φ : F.Property → F.Prop') : F.Prop' :=
  mbox (mallact fun z => mequiv (φ z) (mallposs fun ψ => mimp (Φ ψ) (ψ z)))

/-- The axioms of `Notes.GoedelVariantHOML2`, in source order. -/
structure Axioms : Prop where
  Ax1 : ∀ φ ψ : F.Property, valid (mimp (mand (P φ) (P ψ)) (P (mconpred φ ψ)))
  Ax2a : ∀ φ : F.Property, valid (mexclor (P φ) (P (mnegpred φ)))
  Ax2b : ∀ φ : F.Property, valid (mimp (P φ) (mbox (P φ)))
  Ax3 : valid (P E)
  Ax4 : ∀ φ ψ : F.Property, valid (mimp (mand (P φ) (PInc φ ψ)) (P ψ))
  Ax1Gen : ∀ (Φ : F.Property → F.Prop') (φ : F.Property),
    valid (mimp (mand (PosProps P Φ) (ConjOfPropsFrom φ Φ)) (P φ))

/-- `UniqueEss2`: two essences of the same individual are necessarily (Leibniz) identical. -/
def UniqueEss2 (F : Frame) : Prop :=
  ∀ (φ ψ : F.Property) (x : F.Entity), valid (mimp (mand (Ess φ x) (Ess ψ x)) (mbox (mleibeq φ ψ)))

theorem idWorlds_axioms : Axioms idWorldsP where
  Ax1 := fun _ _ _ h => h
  Ax2a := fun φ w => ⟨Classical.em (φ () w), fun ⟨h, hn⟩ => hn h⟩
  Ax2b := fun _ _ hφ _ hv => hv ▸ hφ
  Ax3 := fun _ _ hEss _ hv => ⟨(), trivial, hv ▸ hEss.1⟩
  Ax4 := fun _ _ w ⟨hφ, hinc⟩ => hinc w rfl () trivial hφ
  Ax1Gen := fun _ _ w ⟨pos, cj⟩ => (cj w rfl () trivial).2 fun ψ hψ => pos ψ hψ

theorem idWorlds_not_UniqueEss2 : ¬ UniqueEss2 idWorlds := by
  intro h
  let φ : idWorlds.Property := fun _ _ => True
  let ψ : idWorlds.Property := fun _ v => v = false
  have hφ : Ess φ () false := ⟨trivial, fun χ hχ v hv y _ _ => by cases y; exact hv ▸ hχ⟩
  have hψ : Ess ψ () false := ⟨rfl, fun χ hχ v hv y _ _ => by cases y; exact hv ▸ hχ⟩
  exact idWorlds_two_props_differ (h φ ψ () false ⟨hφ, hψ⟩ false rfl (fun χ _ => χ = φ) rfl).symm

theorem S5_axioms_satisfiable :
    ∃ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty ∧ F.S5 ∧ Axioms P :=
  ⟨idWorlds, idWorldsP, idWorlds_nonempty, idWorlds_S5, idWorlds_axioms⟩

/-- `UniqueEss2` is not a consequence of the variant-2 axioms over S5 frames. -/
theorem UniqueEss2_not_derivable_S5 :
    ¬ ∀ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty → F.S5 → Axioms P → UniqueEss2 F :=
  fun h => idWorlds_not_UniqueEss2 (h idWorlds idWorldsP idWorlds_nonempty idWorlds_S5 idWorlds_axioms)

end GoedelV2

/-! ## Mixed quantifiers: `Notes.GoedelVariantHOML2AndersonQuant` -/

namespace GoedelV2AQ

variable {F : Frame} (P : F.Property → F.Prop')

/-- Upstream `PInc φ ψ := □(∀ᵐ (y : e), φ y →ᵐ ψ y)` (possibilist). -/
def PInc (φ ψ : F.Property) : F.Prop' := mbox (mallposs fun y : F.Entity => mimp (φ y) (ψ y))

def Ess (φ : F.Property) (x : F.Entity) : F.Prop' :=
  mand (φ x) (mallposs fun ψ : F.Property => mimp (ψ x) (PInc φ ψ))

/-- Necessary existence, actualist (upstream `E x := ∀ᵐ φ, Ess φ x →ᵐ □(∃ᴱ x, φ x)`). -/
def E (x : F.Entity) : F.Prop' :=
  mallposs fun φ : F.Property => mimp (Ess φ x) (mbox (mexiact fun x => φ x))

/-- Upstream `ConjOfPropsFrom φ Φ := □(∀ᵐ z, φ z ↔ᵐ (∀ᵐ ψ, Φ ψ →ᵐ ψ z))` (possibilist). -/
def ConjOfPropsFrom (φ : F.Property) (Φ : F.Property → F.Prop') : F.Prop' :=
  mbox (mallposs fun z : F.Entity => mequiv (φ z) (mallposs fun ψ => mimp (Φ ψ) (ψ z)))

/-- The axioms of `Notes.GoedelVariantHOML2AndersonQuant`, in source order. -/
structure Axioms : Prop where
  Ax1 : ∀ φ ψ : F.Property, valid (mimp (mand (P φ) (P ψ)) (P (mconpred φ ψ)))
  Ax2a : ∀ φ : F.Property, valid (mexclor (P φ) (P (mnegpred φ)))
  Ax2b : ∀ φ : F.Property, valid (mimp (P φ) (mbox (P φ)))
  Ax3 : valid (P E)
  Ax4 : ∀ φ ψ : F.Property, valid (mimp (mand (P φ) (PInc φ ψ)) (P ψ))
  Ax1Gen : ∀ (Φ : F.Property → F.Prop') (φ : F.Property),
    valid (mimp (mand (GoedelV2.PosProps P Φ) (ConjOfPropsFrom φ Φ)) (P φ))

def UniqueEss2 (F : Frame) : Prop :=
  ∀ (φ ψ : F.Property) (x : F.Entity), valid (mimp (mand (Ess φ x) (Ess ψ x)) (mbox (mleibeq φ ψ)))

theorem idWorlds_axioms : Axioms idWorldsP where
  Ax1 := fun _ _ _ h => h
  Ax2a := fun φ w => ⟨Classical.em (φ () w), fun ⟨h, hn⟩ => hn h⟩
  Ax2b := fun _ _ hφ _ hv => hv ▸ hφ
  Ax3 := fun _ _ hEss _ hv => ⟨(), trivial, hv ▸ hEss.1⟩
  Ax4 := fun _ _ w ⟨hφ, hinc⟩ => hinc w rfl () hφ
  Ax1Gen := fun _ _ w ⟨pos, cj⟩ => (cj w rfl ()).2 fun ψ hψ => pos ψ hψ

theorem idWorlds_not_UniqueEss2 : ¬ UniqueEss2 idWorlds := by
  intro h
  let φ : idWorlds.Property := fun _ _ => True
  let ψ : idWorlds.Property := fun _ v => v = false
  have hφ : Ess φ () false := ⟨trivial, fun χ hχ v hv y _ => by cases y; exact hv ▸ hχ⟩
  have hψ : Ess ψ () false := ⟨rfl, fun χ hχ v hv y _ => by cases y; exact hv ▸ hχ⟩
  exact idWorlds_two_props_differ (h φ ψ () false ⟨hφ, hψ⟩ false rfl (fun χ _ => χ = φ) rfl).symm

theorem S5_axioms_satisfiable :
    ∃ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty ∧ F.S5 ∧ Axioms P :=
  ⟨idWorlds, idWorldsP, idWorlds_nonempty, idWorlds_S5, idWorlds_axioms⟩

theorem UniqueEss2_not_derivable_S5 :
    ¬ ∀ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty → F.S5 → Axioms P → UniqueEss2 F :=
  fun h => idWorlds_not_UniqueEss2 (h idWorlds idWorldsP idWorlds_nonempty idWorlds_S5 idWorlds_axioms)

end GoedelV2AQ

/-! ## Possibilist: `Notes.GoedelVariantHOML2poss` -/

namespace GoedelV2Poss

variable {F : Frame} (P : F.Property → F.Prop')

/-- Necessary existence, possibilist (upstream `E x := ∀ᵐ φ, Ess φ x →ᵐ □(∃ᵐ x, φ x)`); `Ess`,
`PInc` and `ConjOfPropsFrom` are those of the mixed version. -/
def E (x : F.Entity) : F.Prop' :=
  mallposs fun φ : F.Property => mimp (GoedelV2AQ.Ess φ x) (mbox (mexiposs fun x => φ x))

/-- The axioms of `Notes.GoedelVariantHOML2poss`, in source order. -/
structure Axioms : Prop where
  Ax1 : ∀ φ ψ : F.Property, valid (mimp (mand (P φ) (P ψ)) (P (mconpred φ ψ)))
  Ax2a : ∀ φ : F.Property, valid (mexclor (P φ) (P (mnegpred φ)))
  Ax2b : ∀ φ : F.Property, valid (mimp (P φ) (mbox (P φ)))
  Ax3 : valid (P E)
  Ax4 : ∀ φ ψ : F.Property, valid (mimp (mand (P φ) (GoedelV2AQ.PInc φ ψ)) (P ψ))
  Ax1Gen : ∀ (Φ : F.Property → F.Prop') (φ : F.Property),
    valid (mimp (mand (GoedelV2.PosProps P Φ) (GoedelV2AQ.ConjOfPropsFrom φ Φ)) (P φ))

theorem idWorlds_axioms : Axioms idWorldsP where
  Ax1 := fun _ _ _ h => h
  Ax2a := fun φ w => ⟨Classical.em (φ () w), fun ⟨h, hn⟩ => hn h⟩
  Ax2b := fun _ _ hφ _ hv => hv ▸ hφ
  Ax3 := fun _ _ hEss _ hv => ⟨(), hv ▸ hEss.1⟩
  Ax4 := fun _ _ w ⟨hφ, hinc⟩ => hinc w rfl () hφ
  Ax1Gen := fun _ _ w ⟨pos, cj⟩ => (cj w rfl ()).2 fun ψ hψ => pos ψ hψ

theorem S5_axioms_satisfiable :
    ∃ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty ∧ F.S5 ∧ Axioms P :=
  ⟨idWorlds, idWorldsP, idWorlds_nonempty, idWorlds_S5, idWorlds_axioms⟩

/-- `UniqueEss2` (with the possibilist essence of the mixed version) is not a consequence of
the possibilist variant-2 axioms over S5 frames. -/
theorem UniqueEss2_not_derivable_S5 :
    ¬ ∀ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty → F.S5 → Axioms P →
      GoedelV2AQ.UniqueEss2 F :=
  fun h => GoedelV2AQ.idWorlds_not_UniqueEss2
    (h idWorlds idWorldsP idWorlds_nonempty idWorlds_S5 idWorlds_axioms)

end GoedelV2Poss

end PhilosophyPilot
