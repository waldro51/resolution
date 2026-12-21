import Desingularization.RegularLocalRing.RegularLocalRingQuotient

namespace Desingularization.RegularLocalRings.Normality

namespace IsRegularLocalRing

instance (priority := 100) instIsDomain {R : Type*} [CommRing R]
    [IsRegularLocalRing R] : IsDomain R :=
  IsRegularLocalRing.isDomain R

end IsRegularLocalRing

end Desingularization.RegularLocalRings.Normality
