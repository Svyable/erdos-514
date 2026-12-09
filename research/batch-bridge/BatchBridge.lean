module

@[expose] public section

namespace BensonBridge

universe u v w z i j

/-- A menu whose one reply can handle every challenge in a batch. -/
def HandlesBatches {X : Type u} {Y : Type v} {I : Type i} (J : Type j)
    (R : X → Y → Prop) (menu : I → Y) : Prop :=
  ∀ batch : J → X, ∃ k : I, ∀ t : J, R (batch t) (menu k)

/-- A challenge/response reduction lifts to batches without exchanging quantifiers. -/
theorem transfer {X : Type u} {Y : Type v} {U : Type w} {V : Type z}
    {I : Type i} {J : Type j} {R : X → Y → Prop} {S : U → V → Prop}
    (encode : X → U) (decode : V → Y)
    (sound : ∀ x a, S (encode x) a → R x (decode a))
    {menu : I → V} (h : HandlesBatches J S menu) :
    HandlesBatches J R (fun k => decode (menu k)) := by
  intro batch
  obtain ⟨k, hk⟩ := h (fun t => encode (batch t))
  exact ⟨k, fun t => sound (batch t) (menu k) (hk t)⟩

/-- Mutual reductions preserve the realizable pairs of menu and batch index types. -/
theorem exists_menu_iff {X : Type u} {Y : Type v} {U : Type w} {V : Type z}
    {I : Type i} {J : Type j} {R : X → Y → Prop} {S : U → V → Prop}
    (e : X → U) (d : V → Y) (e' : U → X) (d' : Y → V)
    (h : ∀ x a, S (e x) a → R x (d a))
    (h' : ∀ x a, R (e' x) a → S x (d' a)) :
    (∃ m : I → Y, HandlesBatches J R m) ↔ (∃ m : I → V, HandlesBatches J S m) := by
  constructor
  · intro hx
    obtain ⟨m, hm⟩ := hx
    exact ⟨_, transfer e' d' h' hm⟩
  · intro hx
    obtain ⟨m, hm⟩ := hx
    exact ⟨_, transfer e d h hm⟩

/-- One blocker per reply defeats a whole menu when the batch can index it. -/
theorem no_menu_of_blockers {X : Type u} {Y : Type v} {I : Type i} {J : Type j}
    {R : X → Y → Prop} {m : I → Y} (embed : I → J) (f : J → X)
    (blocks : ∀ k, ¬ R (f (embed k)) (m k)) :
    ¬ HandlesBatches J R m := by
  intro h
  obtain ⟨k, hk⟩ := h f
  exact blocks k (hk (embed k))

#print axioms transfer
#print axioms exists_menu_iff
#print axioms no_menu_of_blockers

end BensonBridge
