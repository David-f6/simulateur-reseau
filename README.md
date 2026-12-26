# Simulateur de réseau

Commutation, VLAN, STP, ARP, VRRP et OSPF simulés trame par trame, avec une CLI sur chaque équipement.

**[Essayer en ligne](https://david-f6.github.io/simulateur-reseau/)**

## Ce qui est simulé

- **Niveau 2** : apprentissage MAC, diffusion, VLAN en access et trunk 802.1Q, STP avec racine et port bloqué
- **Niveau 3** : ARP, routage inter-VLAN, TTL, messages ICMP, traceroute
- **VRRP** : passerelle virtuelle, bascule et ARP gratuit
- **OSPF** : hello et dead timer, états des voisins, DR et BDR, LSA de types 1 et 2, acquittements, Dijkstra, ECMP
- **CLI** : `show ip route`, `show ip ospf neighbor`, `show spanning-tree`, `conf t`, `shutdown`, `ip ospf cost`… Les abréviations marchent
- **Capture** par lien, exportable en `.pcap`

## À essayer

1. *DR et BDR sur un LAN* : coupe le lien entre R2 et SW1. Les autres routeurs n'y voient rien avant la fin du dead timer.
2. *Campus redondant* : arrête la passerelle active. La MAC virtuelle ne change pas, seul le port du switch change.
3. *Boucle de switchs* : change la racine avec `spanning-tree priority 4096`.

## Simplifications

- Minuteries raccourcies, avec le même rapport que les vraies : hello 2 s, dead 8 s
- STP est calculé d'un coup, puis appliqué après une seconde. Un seul arbre pour tous les VLAN
- Une seule aire OSPF. L'échange de base tient en un message
- L'export `.pcap` contient ARP, les pings et les hello OSPF

## Lancer

Ouvre `index.html` dans un navigateur. Il n'y a rien à installer.

Pour les tests, avec Node 22 : `node --test tests/engine.test.js`

## Mettre en ligne

Dans Settings, Pages, choisis « GitHub Actions » comme source. Chaque push sur `main` lance les tests, puis publie le site.
