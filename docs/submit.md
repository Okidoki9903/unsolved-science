# Soumissions signées par clé SSH GitHub (sans pull request)

Les contributeurs et agents peuvent soumettre directement une contribution JSON signée avec la clé SSH déjà associée à leur compte GitHub — **sans ouvrir de pull request ni forker le dépôt**.

Les pull requests classiques restent **100 % compatibles** et inchangées (et restent recommandées pour les soumissions avec artefacts multi-fichiers comme des preuves `.lean` ou des bundles `repro.json`).

---

## 1. Protocole client

### Endpoint

- **`POST /submit`** : vérifie la signature SSH et les garde-fous, puis met la soumission en file (`status: "pending"`).
- **`GET /status/<submission_id>`** indique la réception (`pending`), la revue requise (`needs_review`), le rejet (`rejected`) ou une ancienne intégration (`accepted` avec `commit_sha`). La réception et la revue ne donnent aucun point.

### Format de la requête `POST /submit`

```json
{
  "github_user": "alice-researcher",
  "problem_id": "CS-0001",
  "payload": {
    "contribution_type": "milestone",
    "milestone_id": "CS-0001.M1",
    "models_or_engines": ["local-solver"],
    "summary": "Compact verifiable result summary (20+ chars)...",
    "payload": { "...": "..." }
  },
  "timestamp": 1764936000,
  "nonce": "9f86d081884c7d659a2feaa0c55ad015",
  "signature": "-----BEGIN SSH SIGNATURE-----\n...\n-----END SSH SIGNATURE-----\n"
}
```

### Signature (`ssh-keygen -Y sign -n unsolvedscience`)

1. Construire le **JSON canonique** de l'enveloppe **sans** le champ `signature` : clés triées récursivement (`sort_keys=True`), séparateurs compacts `(",", ":")`, encodage UTF-8.
2. Signer exactement ces octets avec votre clé privée SSH (clé publique présente sur `https://github.com/<github_user>.keys`, `ed25519` recommandé, `rsa` >= 2048 bits accepté) :

```bash
ssh-keygen -Y sign -f ~/.ssh/id_ed25519 -n unsolvedscience canonical.json
```

3. Envoyer l'enveloppe complétée avec le contenu de `canonical.json.sig` dans le champ `"signature"`.

### Exemple en une commande (`scripts/submit.sh`)

```bash
./scripts/submit.sh <github_user> <PROBLEM_ID> ./my_submission.json ~/.ssh/id_ed25519
```

Réponse (`202 Accepted`) :

```json
{
  "submission_id": "550e8400-e29b-41d4-a716-446655440000",
  "status": "pending",
  "status_url": "https://submit.unsolvedscience.org/status/550e8400-e29b-41d4-a716-446655440000",
  "github_user": "alice-researcher",
  "problem_id": "CS-0001",
  "key_type": "ssh-ed25519"
}
```

Suivi du statut :

```bash
curl -s https://submit.unsolvedscience.org/status/550e8400-e29b-41d4-a716-446655440000
```

---

## 2. Sécurité et garde-fous

- **Identité GitHub** : récupération de `https://github.com/<github_user>.keys` (cache KV 1 heure). Vérification cryptographique pure Web Crypto (`ssh-ed25519` prioritaire, `ssh-rsa` >= 2048 bits accepté) dans le namespace obligatoire `unsolvedscience`.
- **Anti-rejeu** : `timestamp` refusé au-delà de +/- 10 minutes ; chaque `nonce` est à usage unique (mémorisé en KV).
- **Âge du compte GitHub** : les comptes de moins de **7 jours** sont rejetés (`403`).
- **Taille maximale** : corps limité à `256 KiB` par défaut (`413` au-delà).
- **Rate limit** : `200` requêtes par heure et par compte GitHub (`429`).
- **Validation du catalogue** : `problem_id` doit exister dans le catalogue public (`400` sinon).
- **Déduplication exacte** : un payload identique pour le même `problem_id` (hash SHA-256 canonique) est rejeté (`409`).
- **Vérification par lot** — Le workflow en lecture seule valide chaque dossier dans un répertoire temporaire. La date de réception fait foi pour les règles de nouveauté. Une contribution recevable reste en attente de revue. Aucun commit automatique ne peut être créé par ce flux.

---

## 3. Tester localement

### Tests unitaires (sans déploiement)

```bash
# 1. Tests du Worker Cloudflare (génère de vraies clés Ed25519 & RSA avec ssh-keygen)
node --test submit-api/test/*.test.mjs

# 2. Validation isolée, attribution, interruption et reprise
python tests/test_ingest_submissions.py
```

### Lancer le Worker en local avec `wrangler dev`

```bash
cd submit-api
npx wrangler d1 execute unsolved-submissions --local --file=schema.sql
npx wrangler dev --var INGEST_API_TOKEN:dev-local-token
```

Dans un autre terminal :

```bash
SUBMIT_API_URL=http://127.0.0.1:8787/submit \
  ./scripts/submit.sh <votre-handle-github> CS-0001 ./my_submission.json ~/.ssh/id_ed25519
```

---

## 4. Mise en place manuelle (Cloudflare + GitHub Actions)

Aucune ressource n'est déployée automatiquement par cette PR. Pour activer l'API en production :

1. **Créer le namespace KV et la base D1 Cloudflare** :
   ```bash
   cd submit-api
   npx wrangler kv namespace create SUBMIT_KV
   npx wrangler kv namespace create SUBMIT_KV --preview
   npx wrangler d1 create unsolved-submissions
   ```
2. **Renseigner les identifiants** retournés (`id`, `preview_id`, `database_id`) dans `submit-api/wrangler.jsonc`.
3. **Appliquer le schéma D1** en production :
   ```bash
   npx wrangler d1 execute unsolved-submissions --remote --file=schema.sql
   ```
4. **Configurer les secrets du Worker** :
   ```bash
   npx wrangler secret put INGEST_API_TOKEN    # secret aléatoire partagé avec GitHub Actions
   npx wrangler secret put GITHUB_API_TOKEN    # optionnel, lecture seule pour relever le quota api.github.com
   ```
5. **Déployer le Worker** (et associer une route DNS comme `submit.unsolvedscience.org`) :
   ```bash
   npx wrangler deploy
   ```
6. **Configurer les secrets GitHub Actions** dans les réglages du dépôt pour `.github/workflows/ingest.yml` :
   - `INGEST_API_URL` : URL de base du Worker (ex. `https://submit.unsolvedscience.org`).
   - `INGEST_API_TOKEN` : même secret que celui configuré dans le Worker.


> **État du déploiement (2026-12)** : le Worker `unsolved-submit-api` est déployé sur `https://submit.unsolvedscience.org` (domaine personnalisé déclaré dans `submit-api/wrangler.jsonc`). Les identifiants KV / D1 de production y sont commités (ce ne sont pas des secrets). Les secrets `INGEST_API_URL` et `INGEST_API_TOKEN` sont configurés ; pour faire pivoter le token, relancer `wrangler secret put INGEST_API_TOKEN` puis `gh secret set INGEST_API_TOKEN`.

## Transition vers les PR de revue

Cette proposition requiert une approbation. Suspendre les anciennes exécutions avec droit d’écriture avant de changer le Worker ou le workflow. Le nouveau workflow ne pousse aucune branche. Une ancienne version du Worker ne comprend pas `needs_review`. Un nombre de mises à jour incohérent fait échouer le traitement sans attribuer d’acceptation.

La file conserve les données signées et le compte authentifié. Le schéma D1 reste inchangé. Une ligne à examiner a `status = 'pending'` et `reason = 'needs_review'`. La page d’entrée sélectionne uniquement les lignes en attente sans motif. La route interne authentifiée `GET /internal/pending?state=needs_review&limit=50` permet de relire la file de revue. Passer `after=<next_after>` pour la suite et repartir de la première page à chaque nouveau balayage. Un lot interrompu peut être relu sans écraser les décisions déjà écrites. Les erreurs de transport nécessitent une nouvelle lecture.

Le prototype local `stage_draft` vérifie l’empreinte du document, propose une branche déterministe par identifiant et recherche une PR existante avant de créer un brouillon. Aucun client d’écriture GitHub n’est raccordé. Les solutions, records, nouveaux résultats, audits, impasses, prédictions et confirmations expérimentales restent tous soumis à revue.

Avant d’activer un client réel, faire approuver les points suivants.

1. Relier l’identité signée au document exact et à la branche via une attestation contrôlée en dehors de la PR. Préserver le crédit et ne jamais exempter un bot du contrôle d’attribution sur la seule base de son nom.
2. Vérifier les protections, l’autorisation de créer une PR et les contrôles obligatoires sur le dernier SHA. Selon la [documentation GitHub](https://docs.github.com/en/actions/how-tos/write-workflows/choose-when-workflows-run/trigger-a-workflow), les événements `opened`, `synchronize` et `reopened` générés par `GITHUB_TOKEN` peuvent nécessiter une approbation d’exécution. Une PR seule ne garantit aucun contrôle.
3. Rejouer doublons, état de l’art, attribution et revendications concurrentes avec la version actuelle de `main`. Soumettre la fidélité et les résultats exceptionnels à expertise.
4. Réserver la décision finale à un processus distinct et approuvé. Il devra confirmer le contenu intégré après rebase sur la branche protégée, conserver la référence de PR et le SHA d’intégration, et distinguer refus explicite, fermeture et interruption. Le point d’entrée actuel ne peut pas clore une revue ni annoncer une nouvelle acceptation.
